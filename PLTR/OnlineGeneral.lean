import PLTR.OnlineVeryTight
import PLTR.OnlineSlackService
import PLTR.OnlineBandAssembly
import PLTR.OnlineLocalRatio

namespace PLTR.Online

/-- Run the very-tight jobs with small slack immediately, and the remaining
very-tight jobs with the integral, rounded-budget CMS policy. -/
def tightBandPolicy (m : ℕ) : Policy Input := fun t V =>
  let K := 128*(12*m)
  (immediate t (V.filter fun j => taskLaxity j < K)).jobs ∪
    namedCMSPolicy K t (V.filter fun j => K ≤ taskLaxity j)

private theorem tightBand_action (m : ℕ) (J : Input) (t : ℕ) :
    execute (tightBandPolicy m) J t =
      (execute immediate (J.filter fun j => taskLaxity j < 128*(12*m)) t).jobs ∪
      execute (namedCMSPolicy (128*(12*m))) (J.filter fun j => 128*(12*m) ≤ taskLaxity j) t := by
  simp only [execute, visible,tightBandPolicy]
  congr 2 <;> rw [Finset.filter_comm]

theorem tightBand_verified : TightCapacityPolicy tightBandPolicy 3600 := by
  intro m J H hm v d cap tight
  obtain ⟨s,hs,hf⟩ := cap H d
  let U := J.filter fun j => taskLaxity j < 128*(12*m)
  let V := J.filter fun j => 128*(12*m) ≤ taskLaxity j
  have su : U ⊆ J := Finset.filter_subset _ _
  have sv : V ⊆ J := Finset.filter_subset _ _
  have eq : U ∪ V = J := by ext j; by_cases h : taskLaxity j < 128*(12*m) <;> simp [U,V,h,Nat.le_of_not_gt, Nat.not_le_of_gt]
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr; intro j hu hv
    exact (Nat.not_le_of_gt (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have small := veryTightImmediate_fits hm (v.subset su) (d.subset su) (hs.restrict U su)
    (fun t ht => (Finset.card_le_card Finset.inter_subset_left).trans (hf t ht))
    (fun j hj => tight j (su hj)) (fun j hj => (Finset.mem_filter.mp hj).2)
  have big := namedCMSPolicy_serves_tight hm (v.subset sv) (d.subset sv) (hs.restrict V sv)
    (fun t ht => (Finset.card_le_card Finset.inter_subset_left).trans (hf t ht))
    (fun j hj => tight j (sv hj)) (fun j hj => (Finset.mem_filter.mp hj).2)
  constructor
  · have served := (immediate_serves (v.subset su) (d.subset su)).union big.1 disj
    rw [eq] at served
    apply serves_congr served
    intro t _
    exact (tightBand_action m J t).symm
  · intro t ht
    rw [tightBand_action]
    apply (Finset.card_union_le ..).trans
    have hsmall := small t ht
    have hbig := big.2 t ht
    change (execute immediate U t).jobs.card + (execute (namedCMSPolicy _) V t).card ≤ _
    dsimp only at hsmall
    omega

/-- A concrete horizon-oblivious slotted online policy, including its
permanent-pool estimate for the unknown optimal processor count. -/
noncomputable def generalMachine := unknownBandPolicy tightBandPolicy

noncomputable def generalEnergy := energyFromMachine generalMachine

theorem generalMachine_serves {J H} (v : Valid J) (d : EndsBy J H) :
    Serves J H (execute generalMachine J) := unknownBandPolicy_serves tightBand_verified v d

theorem generalMachine_bound {J H m t s} (v : Valid J) (d : EndsBy J H)
    (hs : Serves J H s) (fits : Fits H m s) (ht : t < H) :
    (execute generalMachine J t).card ≤ bandMachineRate 3600 m (maxDemand J)*m :=
  unknownBandPolicy_bound tightBand_verified v d hs fits ht

theorem generalEnergy_serves (q : ℝ) {J H} (v : Valid J) (d : EndsBy J H) :
    Serves J H (fun t => (execute (generalEnergy q) J t).jobs) :=
  energyFromMachine_serves (unknownBandPolicy_machineGuarantee tightBand_verified) q v d

theorem generalEnergy_compatible (q : ℝ) {J H} (v : Valid J) (d : EndsBy J H) :
    Compatible H (fun t => (execute (generalEnergy q) J t).jobs)
      (fun t => (execute (generalEnergy q) J t).on) :=
  energyFromMachine_compatible (unknownBandPolicy_machineGuarantee tightBand_verified) q v d

end PLTR.Online

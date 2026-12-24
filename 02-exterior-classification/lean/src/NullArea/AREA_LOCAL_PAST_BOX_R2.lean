import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

variable {X : Type*} [MetricSpace X]

noncomputable def localPastBoxHeight (Q : Set (ℝ × X)) (l u : ℝ) (x : X) : ℝ :=
  sSup {t | t ∈ Icc l u ∧ (t,x) ∈ Q}

theorem localPastBox_below_graph {Q : Set (ℝ × X)} (ho : IsOpen Q)
    {l u L : ℝ}
    (hcone : ∀ {t r : ℝ} {x y : X}, t ∈ Icc l u → r ∈ Icc l u → (r,y) ∈ Q →
      t + L * dist x y < r → (t,x) ∈ Q)
    {t : ℝ} (ht : t ∈ Ioo l u) (x : X) (hl : (l,x) ∈ Q) : (t,x) ∈ Q ↔ t < localPastBoxHeight Q l u x := by
  constructor
  · intro h
    have hC : Continuous (fun r : ℝ => (r,x)) := continuous_id.prodMk continuous_const
    have hO : IsOpen ((fun r : ℝ => (r,x)) ⁻¹' Q ∩ Ioo l u) :=
      (ho.preimage hC).inter isOpen_Ioo
    obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (show t ∈ _ from ⟨h,ht⟩))
    have ht' : t+ε/2 ∈ ((fun r : ℝ => (r,x)) ⁻¹' Q ∩ Ioo l u) := hu (by
      change dist (t+ε/2) t < ε
      rw [Real.dist_eq,show t+ε/2-t = ε/2 by ring,abs_of_pos (half_pos hε)]
      linarith only [hε])
    have hu' : BddAbove {r | r ∈ Icc l u ∧ (r,x) ∈ Q} := ⟨u,fun _ hr => hr.1.2⟩
    exact lt_of_lt_of_le (by linarith only [hε]) (le_csSup hu' ⟨Ioo_subset_Icc_self ht'.2,ht'.1⟩)
  · intro hh
    have hn : ({r | r ∈ Icc l u ∧ (r,x) ∈ Q} : Set ℝ).Nonempty :=
      ⟨l,⟨le_rfl,(ht.1.trans ht.2).le⟩,hl⟩
    obtain ⟨r,hr,htr⟩ := exists_lt_of_lt_csSup hn hh
    exact hcone (Ioo_subset_Icc_self ht) hr.1 hr.2
      (by simpa only [dist_self,mul_zero,add_zero] using htr)

theorem localPastBox_height_lipschitz {Q : Set (ℝ × X)} {l u L : ℝ}
    (hlu : l ≤ u) (hL : 0 ≤ L) (hl : ∀ x, (l,x) ∈ Q)
    (hcone : ∀ {t r : ℝ} {x y : X}, t ∈ Icc l u → r ∈ Icc l u → (r,y) ∈ Q →
      t + L * dist x y < r → (t,x) ∈ Q) (x y : X) :
    |localPastBoxHeight Q l u x - localPastBoxHeight Q l u y| ≤ L * dist x y := by
  have hf (x : X) : ({r | r ∈ Icc l u ∧ (r,x) ∈ Q} : Set ℝ).Nonempty :=
    ⟨l,⟨le_rfl,hlu⟩,hl x⟩
  have hu (x : X) : BddAbove {r | r ∈ Icc l u ∧ (r,x) ∈ Q} := ⟨u,fun _ hr => hr.1.2⟩
  have hl' (x : X) : l ≤ localPastBoxHeight Q l u x :=
    le_csSup (hu x) ⟨⟨le_rfl,hlu⟩,hl x⟩
  have forward (x y : X) :
      localPastBoxHeight Q l u y ≤ localPastBoxHeight Q l u x + L * dist x y := by
    apply csSup_le (hf y)
    intro r hr
    by_contra! hh
    let b := localPastBoxHeight Q l u x
    let t := (b+r-L*dist x y)/2
    have h0 : 0 ≤ L * dist x y := mul_nonneg hL dist_nonneg
    have hmid : t ∈ Icc l u := by
      have hb : l ≤ b := hl' x
      have h' : b + L * dist x y < r := hh
      have hu' := (show r ∈ Icc l u ∧ (r,y) ∈ Q from hr).1.2
      constructor <;> dsimp only [t] <;> linarith only [hb,h',h0,hu']
    have htr : t + L * dist x y < r := by dsimp only [t,b]; linarith only [hh]
    have htQ := hcone hmid hr.1 hr.2 htr
    have hb : t ≤ b := le_csSup (hu x) ⟨hmid,htQ⟩
    dsimp only [t,b] at hb
    linarith only [hb,hh]
  apply abs_le.mpr
  have hxy := forward x y
  have hyx := forward y x
  rw [dist_comm y x] at hyx
  exact ⟨by linarith only [hxy],by linarith only [hyx]⟩

end EMClassification

#print axioms EMClassification.localPastBox_below_graph
#print axioms EMClassification.localPastBox_height_lipschitz

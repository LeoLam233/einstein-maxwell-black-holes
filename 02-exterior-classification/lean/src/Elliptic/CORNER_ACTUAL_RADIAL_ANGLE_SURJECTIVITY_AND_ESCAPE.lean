import TOD4_GRAPH_ACTUAL_STATIONARY_WHOLE_COLLAR_ORBIT_DESCENT_R3
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! The actual variable-angle map of §4 is onto on each physical
radius. Its height can diverge towards the end: the IVT uses only
the height bound on one fixed compact angular section. The same
radial surjectivity transfers compact escape from the real cut. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

variable {Y B : Type*} [TopologicalSpace Y]

def actualOriginalCollarAngleAfterHeight
    (P : ℝ→Y→Y) (h : ℝ→Y→ℝ) (r : ℝ) (y : Y) : Y :=
  P (-h r y) y

theorem actualOriginalCollar_same_radial_variable_angle_is_onto [CompactSpace Y]
    (P : ℝ→Y→Y) (h : ℝ→Y→ℝ) (r : ℝ)
    (cont : Continuous (fun z : ℝ×Y=>P z.1 z.2)) (hc : Continuous (h r))
    (identity : ∀ y,P 0 y=y) (mul : ∀ s t y,P (s+t) y=P s (P t y)) :
    Surjective (actualOriginalCollarAngleAfterHeight P h r) := by
  intro y
  obtain ⟨M,H⟩ := (isCompact_univ : IsCompact (univ : Set Y)).exists_bound_of_continuousOn hc.continuousOn
  let b : ℝ := |M|+1
  have b₀ : 0<b := by dsimp [b];positivity
  have e (z : Y) : |h r z|≤b := by
    have Z : |h r z|≤M := by simpa only [Real.norm_eq_abs] using H z (mem_univ z)
    exact Z.trans (by dsimp [b];linarith only [le_abs_self M])
  let f := fun t : ℝ=>t-h r (P t y)
  have F : Continuous f := continuous_id.sub (hc.comp (cont.comp (continuous_id.prodMk continuous_const)))
  have L : f (-b)≤0 := by
    have D := (abs_le.mp (e (P (-b) y))).1
    exact sub_nonpos.mpr D
  have R : 0≤f b := by
    have D := (abs_le.mp (e (P b y))).2
    exact sub_nonneg.mpr D
  obtain ⟨t,_,T⟩ := intermediate_value_Icc (show -b≤b by linarith only [b₀]) F.continuousOn
    (show (0:ℝ)∈Icc (f (-b)) (f b) from ⟨L,R⟩)
  have kt : t=h r (P t y) := sub_eq_zero.mp T
  refine ⟨P t y,?_⟩
  change P (-h r (P t y)) (P t y)=y
  rw [←kt,←mul,neg_add_cancel,identity]

theorem actualOriginalCollar_radial_surjectivity_transfers_uniform_compact_escape [CompactSpace Y]
    (P : ℝ→Y→Y) (h : ℝ→Y→ℝ) (b π : ℝ→Y→B) (K : Set B) (a : ℝ)
    (cont : Continuous (fun z : ℝ×Y=>P z.1 z.2))
    (identity : ∀ y,P 0 y=y) (mul : ∀ s t y,P (s+t) y=P s (P t y))
    (hc : ∀ r∈Ioo 0 a,Continuous (h r))
    (same : ∀ r∈Ioo 0 a,∀ y,π r y=b r (actualOriginalCollarAngleAfterHeight P h r y))
    (E : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioo 0 a ∧ ∀ y,π r y∉K) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioo 0 a ∧ ∀ y,b r y∉K := by
  filter_upwards [E] with r R
  refine ⟨R.1,?_⟩
  intro y
  obtain ⟨z,Z⟩ := actualOriginalCollar_same_radial_variable_angle_is_onto P h r cont (hc r R.1) identity mul y
  rw [←Z,←same r R.1 z]
  exact R.2 z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalCollar_same_radial_variable_angle_is_onto
#print axioms EMClassification.Tod4.actualOriginalCollar_radial_surjectivity_transfers_uniform_compact_escape
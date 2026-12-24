import INPUT_FOUNDATION
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FunProp

open scoped InnerProductSpace

namespace EMClassification

/-- The intermediate actual Euclidean 3-chart direction used in the
source's far-tail paths. A single direction works even when the original
two points are collinear or antipodal. -/
theorem farChart_two_vectors_orthogonal_axis (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ inner ℝ x e = 0 ∧ inner ℝ y e = 0 := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 3)) := {x,y}
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (s : Set _)
  have hs : s.card ≤ 2 := by
    change (insert x ({y} : Finset (EuclideanSpace ℝ (Fin 3)))).card ≤ 2
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hK : Module.finrank ℝ K ≤ 2 := (finrank_span_finset_le_card (R:=ℝ) s).trans hs
  have hdim : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = 3 := by
    simpa only [finrank_euclideanSpace_fin] using K.finrank_add_finrank_orthogonal
  have hp : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have huv : (u.val : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => hu (Subtype.ext h)
  have hx : x ∈ K := Submodule.subset_span (by simp [s])
  have hy : y ∈ K := Submodule.subset_span (by simp [s])
  refine ⟨‖u.val‖⁻¹ • u.val, ?_, ?_, ?_⟩
  · have hn : 0 < ‖u.val‖ := norm_pos_iff.mpr huv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal hx u.property,mul_zero]
  · rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal hy u.property,mul_zero]

end EMClassification

namespace EMClassification

/-- A middle leg of the far-cut polygon. The two same-radius orthogonal
actual coordinate lifts use the original Euclidean norm. The inequality
holds for every interpolation parameter, in particular all of [0,1]. -/
theorem trueFar_orthogonal_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E) (L R t : ℝ) (hR : 0 ≤ R) (hL : 2*R^2 < L^2)
    (hx : ‖X‖ = L) (hy : ‖Y‖ = L) (hxy : inner ℝ X Y = 0) :
    R < ‖(1-t) • X + t • Y‖ := by
  have hn : ‖(1-t) • X + t • Y‖^2 = ((1-t)^2+t^2)*L^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hxy]
    simp only [mul_zero,add_zero,norm_smul,Real.norm_eq_abs,hx,hy,mul_pow,sq_abs]
    ring
  have hpoly : 1 ≤ 2*((1-t)^2+t^2) := by nlinarith only [sq_nonneg (2*t-1)]
  have hprod := mul_le_mul_of_nonneg_right hpoly (sq_nonneg L)
  by_contra! hb
  have hsq := mul_le_mul hb hb (norm_nonneg _) hR
  nlinarith only [hL,hprod,hn,hsq]

end EMClassification

namespace EMClassification

abbrev ActualFarSpatial := EuclideanSpace ℝ (Fin 3)

def farAffineSegment (x y : ActualFarSpatial) (t : ℝ) : ActualFarSpatial := (1-t) • x + t • y

theorem farRadialLeg_norm_ge (x : ActualFarSpatial) (c : ℝ) (hc : 1 ≤ c)
    (t : ℝ) (ht : 0 ≤ t) : ‖x‖ ≤ ‖farAffineSegment x (c • x) t‖ := by
  have hcoef : 1 ≤ 1-t+t*c := by nlinarith only [mul_le_mul_of_nonneg_left hc ht]
  unfold farAffineSegment
  rw [smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hcoef)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)

/-- The actual original spatial chart tail has a four-piece affine path
from each point to each other point, all its closed segments in the same
strictly far region. This is not a path in an added model exterior. -/
theorem selectedFarSpatial_polygon (R : ℝ) (hR : 0 ≤ R) (x y : ActualFarSpatial)
    (hx : R < ‖x‖) (hy : R < ‖y‖) :
    ∃ X Z Y : ActualFarSpatial, ∀ t ∈ Set.Icc (0:ℝ) 1,
      R < ‖farAffineSegment x X t‖ ∧ R < ‖farAffineSegment X Z t‖ ∧
      R < ‖farAffineSegment Z Y t‖ ∧ R < ‖farAffineSegment Y y t‖ := by
  obtain ⟨e,he,hxe,hye⟩ := farChart_two_vectors_orthogonal_axis x y
  let L := 2 * (1+‖x‖+‖y‖+R)
  have hX : ‖x‖ < L := by dsimp [L]; linarith [norm_nonneg x,norm_nonneg y]
  have hY : ‖y‖ < L := by dsimp [L]; linarith [norm_nonneg x,norm_nonneg y]
  have hpX := hR.trans_lt hx
  have hpY := hR.trans_lt hy
  have hL := hpX.trans hX
  have h2R : 2*R < L := by dsimp [L]; linarith [norm_nonneg x,norm_nonneg y]
  have hSq : 2*R^2 < L^2 := by
    have hmul₁ := mul_lt_mul_of_pos_left h2R hL
    have h2 : 0 ≤ (2 : ℝ)*R := mul_nonneg (by norm_num) hR
    have hmul₂ : (2*R)*(2*R) ≤ L*(2*R) := mul_le_mul_of_nonneg_right h2R.le h2
    nlinarith only [hmul₁,hmul₂,sq_nonneg R]
  let X := (L/‖x‖) • x
  let Y := (L/‖y‖) • y
  let Z := L • e
  have hXL : ‖X‖ = L := by
    dsimp only [X]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hL hpX),div_mul_cancel₀ _ hpX.ne']
  have hYL : ‖Y‖ = L := by
    dsimp only [Y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hL hpY),div_mul_cancel₀ _ hpY.ne']
  have hZL : ‖Z‖ = L := by
    dsimp only [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL,he,mul_one]
  have hXZ : inner ℝ X Z=0 := by
    dsimp only [X,Z]
    rw [real_inner_smul_left,real_inner_smul_right,hxe,mul_zero,mul_zero]
  have hYZ : inner ℝ Y Z=0 := by
    dsimp only [Y,Z]
    rw [real_inner_smul_left,real_inner_smul_right,hye,mul_zero,mul_zero]
  have hZY : inner ℝ Z Y=0 := inner_eq_zero_symm.mp hYZ
  refine ⟨X,Z,Y,fun t ht => ⟨?_,?_,?_,?_⟩⟩
  · exact hx.trans_le (farRadialLeg_norm_ge x _ ((one_le_div hpX).mpr hX.le) t ht.1)
  · exact trueFar_orthogonal_segment X Z L R t hR hSq hXL hZL hXZ
  · exact trueFar_orthogonal_segment Z Y L R t hR hSq hZL hYL hZY
  · have hrev : farAffineSegment Y y t = farAffineSegment y Y (1-t) := by
      simp [farAffineSegment,add_comm]
    rw [hrev]
    exact hy.trans_le (farRadialLeg_norm_ge y _ ((one_le_div hpY).mpr hY.le) (1-t) (sub_nonneg.mpr ht.2))

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualFarAffineSegment_contMDiff (x y : SpaceModel) :
    ContMDiff RModel CutModel ((⊤ : ENat) : WithTop ENat) (farAffineSegment x y) := by
  apply contMDiff_iff_contDiff.mpr
  unfold farAffineSegment
  fun_prop

/-- Each true Euclidean far affine leg lifts into the *same original*
asymptotic embedding of the original cut, with actual smooth chart velocity.
The original far timelike hypothesis applies pointwise even at its endpoints. -/
theorem ClassificationInput.lift_actual_far_leg
    (H : ClassificationInput (M:=M) (S:=S)) (x y : SpaceModel)
    (inside : ∀ t ∈ Set.Icc (0:ℝ) 1, H.R < ‖farAffineSegment x y t‖) :
    ContMDiffOn RModel STModel ((⊤ : ENat) : WithTop ENat)
      (fun t => H.selectedEnd.ι (farAffineSegment x y t)) (Set.Icc (0:ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, FutureTimelike H.g H.timeDirection
      (H.selectedEnd.ι (farAffineSegment x y t)) (H.T (H.selectedEnd.ι (farAffineSegment x y t)))) := by
  constructor
  · exact H.selectedEnd.smooth.comp (actualFarAffineSegment_contMDiff x y).contMDiffOn
      (fun t ht => H.beyond_original_radius.trans (inside t ht))
  · intro t ht
    exact H.future_tail (farAffineSegment x y t) (inside t ht)

/-- A finite four-leg path on the physical original cut, not a path in a
reference metric substituted after the fact. Only the true compact-path
velocity domination remains to turn the spatial legs into strict spacetime
chronology through the original stationary group. -/
theorem ClassificationInput.actual_far_polygon_on_cut
    (H : ClassificationInput (M:=M) (S:=S)) (x y : SpaceModel)
    (hx : H.R < ‖x‖) (hy : H.R < ‖y‖) :
    ∃ X Z Y : SpaceModel, ∀ t ∈ Set.Icc (0:ℝ) 1,
      H.R < ‖farAffineSegment x X t‖ ∧ H.R < ‖farAffineSegment X Z t‖ ∧
      H.R < ‖farAffineSegment Z Y t‖ ∧ H.R < ‖farAffineSegment Y y t‖ :=
  selectedFarSpatial_polygon H.R (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le x y hx hy

end EMClassification

#print axioms EMClassification.farChart_two_vectors_orthogonal_axis
#print axioms EMClassification.trueFar_orthogonal_segment
#print axioms EMClassification.farRadialLeg_norm_ge
#print axioms EMClassification.selectedFarSpatial_polygon
#print axioms EMClassification.actualFarAffineSegment_contMDiff
#print axioms EMClassification.ClassificationInput.lift_actual_far_leg
#print axioms EMClassification.ClassificationInput.actual_far_polygon_on_cut

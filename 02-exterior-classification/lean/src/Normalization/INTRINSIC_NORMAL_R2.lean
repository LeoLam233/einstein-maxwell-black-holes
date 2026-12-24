import TOD2_NORM_INTRINSIC_SPLIT_R3

/-! Recover the original future unit normal from the same spatial
Gram matrix by a rank-three orthogonal projection. In particular
its coordinate germ need not be assumed smooth as new input. -/
namespace EMClassification
open Set Function Filter
open scoped Matrix
open scoped ContDiff Topology Manifold BigOperators
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 3600000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutProjectTangentCoord (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (Z : F) : E :=
  WithLp.toLp 2 ((h x)⁻¹ *ᵥ fun i=>chartB G (j x) (fderiv ℝ j x (endUnitAxis i)) Z)

def normCutOrthogonalPart (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (Z : F) : F :=
  Z-(fderiv ℝ j x) (normCutProjectTangentCoord G j h x Z)

def normCutNormalizedOrthogonalPart (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (Z : F) : F :=
  let U := normCutOrthogonalPart G j h x Z
  (Real.sqrt (-chartB G (j x) U U))⁻¹ • U

theorem norm_cut_tangent_projection_actual_orthogonal (G : Cov2) (j : E→F)
    (h : SpatialCov2) (x : E) (Z : F)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det) (v : E) :
    chartB G (j x) (fderiv ℝ j x v) (normCutOrthogonalPart G j h x Z)=0 := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let p := normCutProjectTangentCoord G j h x Z
  have q (i : Ix3) : g (J (endUnitAxis i)) Z=g (J (endUnitAxis i)) (J p) := by
    rw [←norm_cut_true_metric_all_slots G j h x (endUnitAxis i) p eh,norm_endPair_axis_left]
    change _ = ((h x) *ᵥ ((h x)⁻¹ *ᵥ fun k=>g (J (endUnitAxis k)) Z)) i
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hinv,Matrix.one_mulVec]
  change g (J v) (Z-J p)=0
  rw [map_sub,sub_eq_zero,←sum_smul_endUnitAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,q]

theorem norm_cut_normal_line_coordinate (G : Cov2) (j : E→F)
    (h : SpatialCov2) (x : E) (N U : F)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det)
    (sym : ∀u v,chartB G (j x) u v=chartB G (j x) v u)
    (hN : chartB G (j x) N N= -1)
    (orth : ∀v,chartB G (j x) N (fderiv ℝ j x v)=0)
    (orthU : ∀v,chartB G (j x) (fderiv ℝ j x v) U=0) :
    ∃s:ℝ,U=s • N := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  obtain ⟨s,v,e⟩ := norm_original_normal_tangent_span g N J hN orth
    (norm_cut_immersion_injective_from_induced_det G j h x eh hinv) U
  have H (i : Ix3) : endMatrixPair (h x) (endUnitAxis i) v=0 := by
    have Q := orthU (endUnitAxis i)
    rw [e,map_add,map_smul,smul_eq_mul,sym (J (endUnitAxis i)) N,orth,mul_zero,zero_add] at Q
    exact (norm_cut_true_metric_all_slots G j h x _ _ eh).trans Q
  have m : (h x) *ᵥ (fun i=>v i)=0 := by
    funext i
    rw [←norm_endPair_axis_left,H]
    rfl
  have z := congrArg (fun p:Ix3→ℝ=>(h x)⁻¹ *ᵥ p) m
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at z
  have V : v=0 := by ext i; exact congrFun z i
  exact ⟨s,by rw [e,V,map_zero,add_zero]⟩

theorem norm_cut_canonical_normal_is_actual (G : Cov2) (j : E→F)
    (h : SpatialCov2) (x : E) (N Z W : F)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det)
    (sym : ∀u v,chartB G (j x) u v=chartB G (j x) v u)
    (hN : chartB G (j x) N N= -1)
    (orth : ∀v,chartB G (j x) N (fderiv ℝ j x v)=0)
    (futureN : chartB G (j x) N W<0)
    (futureZ : chartB G (j x) (normCutOrthogonalPart G j h x Z) W<0) :
    normCutNormalizedOrthogonalPart G j h x Z=N := by
  let U := normCutOrthogonalPart G j h x Z
  let g := chartB G (j x)
  obtain ⟨s,e⟩ := norm_cut_normal_line_coordinate G j h x N U eh hinv sym hN orth
    (norm_cut_tangent_projection_actual_orthogonal G j h x Z eh hinv)
  have sp : 0<s := by
    have q : g U W<0 := futureZ
    rw [e,map_smul,smul_apply,smul_eq_mul] at q
    exact pos_of_mul_neg_left q futureN.le
  have GN : g N N= -1 := hN
  change (Real.sqrt (-g U U))⁻¹ • U=N
  have nn : g (s • N) (s • N)= -s^2 := by
    simp [map_smul,smul_eq_mul,GN]
    ring
  rw [e,nn,neg_neg,Real.sqrt_sq sp.le,smul_smul,inv_mul_cancel₀ sp.ne',one_smul]

end
end EMClassification
#print axioms EMClassification.norm_cut_tangent_projection_actual_orthogonal
#print axioms EMClassification.norm_cut_normal_line_coordinate
#print axioms EMClassification.norm_cut_canonical_normal_is_actual

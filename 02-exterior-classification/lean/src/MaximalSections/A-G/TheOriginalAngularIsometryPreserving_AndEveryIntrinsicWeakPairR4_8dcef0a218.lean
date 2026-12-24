import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace EMClassification.Tod4
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
 [MeasurableSpace Y][BorelSpace Y]

/-- The sole input is preservation of the same two physical tensors. No
independently chosen current or normalized local density is transported. -/
theorem c30rTod5_the_true_angle_isometry_and_its_invariant_drift_push_forward_exactly_the_actual_raised_current
    (γ:∀x:Y,TangentSpace I₂ x→L[ℝ]TangentSpace I₂ x→L[ℝ]ℝ)
    (h:∀x:Y,TangentSpace I₂ x→L[ℝ]ℝ)
    (pos:∀x v,v≠0→0<γ x v v)
    (P:Y≃ₜY)(ps:ContMDiff I₂ I₂ ∞ P)(qs:ContMDiff I₂ I₂ ∞ P.symm)
    (iso:∀x v w,γ (P x) (mfderiv I₂ I₂ P x v) (mfderiv I₂ I₂ P x w)=γ x v w)
    (inv:∀x v,h (P x) (mfderiv I₂ I₂ P x v)=h x v)
    (u:Y→ℝ)(us:ContMDiff I₂ I₁ ∞ u)
    (X V:∀x:Y,TangentSpace I₂ x)
    (xr:∀x w,γ x (X x) w=(show ℝ from mfderiv I₂ I₁ u x w)+u x*h x w)
    (vr:∀x w,γ x (V x) w=(show ℝ from mfderiv I₂ I₁ (u∘P) x w)+u (P x)*h x w):
    ∀x,mfderiv I₂ I₂ P x (V x)=X (P x) := by
  intro x
  let L:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ P x
  have injective:Injective L:=by
    intro v w eq
    have hz:L (v-w)=0:=by rw [map_sub,eq,sub_self]
    by_contra D
    have vn:(v-w:TangentSpace I₂ x)≠0:=sub_ne_zero.mpr D
    have h:=iso x (v-w) (v-w)
    change γ (P x) (L (v-w)) (L (v-w))=γ x (v-w) (v-w) at h
    rw [hz] at h
    have zz:γ (P x) (0:TangentSpace I₂ (P x)) 0=0:=by simp
    rw [zz] at h
    exact (ne_of_gt (pos x _ vn)) h.symm
  have onto:Surjective L:=(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp injective
  have pair(w:TangentSpace I₂ (P x)):γ (P x) (L (V x)) w=γ (P x) (X (P x)) w:=by
    obtain ⟨v,c⟩:=onto (show Ω from w)
    have d:=mfderiv_comp_apply x (us.mdifferentiableAt (by simp)) (ps.mdifferentiableAt (by simp)) (v:TangentSpace I₂ x)
    change (show ℝ from mfderiv I₂ I₁ (u∘P) x v)=(show ℝ from mfderiv I₂ I₁ u (P x) (L v)) at d
    have hr:=inv x (v:TangentSpace I₂ x)
    change h (P x) (L v)=h x v at hr
    have rr:γ (P x) (L (V x)) (L v)=γ x (V x) v:=iso x (V x) v
    rw [vr,d,←hr,←xr] at rr
    exact (show L v=w from c) ▸ rr
  let v₀:TangentSpace I₂ (P x):=mfderiv I₂ I₂ P x (V x)
  have pair₀(w:TangentSpace I₂ (P x)):γ (P x) v₀ w=γ (P x) (X (P x)) w:=pair w
  by_contra no
  let w:TangentSpace I₂ (P x):=v₀-X (P x)
  have wn:w≠0:=sub_ne_zero.mpr no
  have zero:γ (P x) w w=0:=by
    have vv:γ (P x) w=γ (P x) v₀-γ (P x) (X (P x)):=map_sub (γ (P x)) v₀ (X (P x))
    calc
      _=(γ (P x) v₀-γ (P x) (X (P x))) w:=DFunLike.congr_fun vv w
      _=γ (P x) v₀ w-γ (P x) (X (P x)) w:=rfl
      _=0:=sub_eq_zero.mpr (pair₀ w)
  exact (ne_of_gt (pos (P x) w wn)) zero

theorem c30rTod5_the_same_area_preserving_actual_angular_motion_transports_every_intrinsic_weak_test
    (P:Y≃ₜY)(ps:ContMDiff I₂ I₂ ∞ P)(qs:ContMDiff I₂ I₂ ∞ P.symm)
    (μ:Measure Y)(mp:MeasurePreserving P μ μ)
    (X V:∀x:Y,TangentSpace I₂ x)
    (geo:∀x,mfderiv I₂ I₂ P x (V x)=X (P x))
    (zero:∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→∫x,(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ=0):
    ∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→∫x,(show ℝ from mfderiv I₂ I₁ ψ x (V x)) ∂μ=0 := by
  intro ψ ψs
  let φ:=ψ∘P.symm
  have φs:ContMDiff I₂ I₁ ∞ φ:=ψs.comp qs
  let f:=fun x:Y=>(show ℝ from mfderiv I₂ I₁ φ x (X x))
  have eq:(φ∘P)=ψ:=funext (fun x=>congrArg ψ (P.symm_apply_apply x))
  have pairs(x:Y):mfderiv I₂ I₁ ψ x (V x)=f (P x):=by
    have t:=mfderiv_comp_apply x (φs.mdifferentiableAt (by simp)) (ps.mdifferentiableAt (by simp)) (V x)
    rw [eq,geo] at t
    exact t
  have emb:MeasurableEmbedding (P:Y→Y):=P.toMeasurableEquiv.measurableEmbedding
  calc
    _=∫x,f (P x) ∂μ:=integral_congr_ae (Eventually.of_forall pairs)
    _=∫x,f x ∂μ:=mp.integral_comp emb f
    _=0:=zero φ φs

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_angle_isometry_and_its_invariant_drift_push_forward_exactly_the_actual_raised_current
#print axioms EMClassification.Tod4.c30rTod5_the_same_area_preserving_actual_angular_motion_transports_every_intrinsic_weak_test
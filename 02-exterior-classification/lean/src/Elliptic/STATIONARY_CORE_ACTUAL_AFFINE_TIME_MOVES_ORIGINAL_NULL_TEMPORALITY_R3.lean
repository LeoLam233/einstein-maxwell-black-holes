import CAUSAL_ACTUAL_COVER_STATIONARY_ORDER
import TOD4_STATIONARY_CORE_ACTUAL_TEMPORAL_AFFINE_EXTENSION_SAME_SECTION_JET_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The scalar derivative of the actual manifold time in the fixed real
model. The codomain is explicitly ℝ, not an inferred order on a tangent type. -/
def actualStationaryRealTangent {r : ℝ} (v : TangentSpace RModel r) : ℝ := v

/-- The exact affine stationary extension of the core time transports its
original temporal differential along the entire real orbit, including
true null directions. Only the local affine relation around the actual
translated point is needed, so no choice of extension outside the DOC is
visible to the differential. -/
theorem ClassificationInput.actual_stationary_affine_time_translates_original_temporality
    (H : ClassificationInput (M:=M) (S:=S)) (u : M→ℝ) (x : M) (t : ℝ)
    (D₀ : MDifferentiableAt STModel RModel u x)
    (D₁ : MDifferentiableAt STModel RModel u (H.flow.eval t x))
    (shift : (u∘H.flow.eval (-t)) =ᶠ[𝓝 (H.flow.eval t x)] (fun w=>u w-t))
    (positive : ∀ v : TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel u x v)) :
    ∀ w : TVec (H.flow.eval t x),FutureCausal H.g H.timeDirection (H.flow.eval t x) w→
      0<actualStationaryRealTangent (mfderiv STModel RModel u (H.flow.eval t x) w) := by
  intro w W
  let y := H.flow.eval t x
  let f := H.flow.eval (-t)
  let l := fun r : ℝ=>r-t
  have R : f y=x := by
    change H.flow.eval (-t) (H.flow.eval t x)=x
    rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have F : MDifferentiableAt STModel STModel f y :=
    (H.metric_stationary (-t)).1.contMDiffAt.mdifferentiableAt (by simp)
  have U : MDifferentiableAt STModel RModel u (f y) := by rw [R]; exact D₀
  have J : HasFDerivAt l (ContinuousLinearMap.id ℝ ℝ) (u y) :=
    (hasFDerivAt_id (u y)).sub_const t
  have DT : MDifferentiableAt RModel RModel l (u y) := J.differentiableAt.mdifferentiableAt
  have eq : (u∘f)=ᶠ[𝓝 y](l∘u) := shift
  have hs := mfderiv_comp y U F
  rw [eq.mfderiv_eq] at hs
  have hr := mfderiv_comp y DT D₁
  have rp := congrArg (fun A : TVec y→L[ℝ] TangentSpace RModel (l (u y))=>
    actualStationaryRealTangent (A w)) hr
  have tr (v : TangentSpace RModel (u y)) :
      actualStationaryRealTangent (mfderiv RModel RModel l (u y) v)=actualStationaryRealTangent v := by
    rw [mfderiv_eq_fderiv,J.fderiv]
    rfl
  have rw' :
      actualStationaryRealTangent (mfderiv STModel RModel (l∘u) y w)=
      actualStationaryRealTangent (mfderiv STModel RModel u y w) :=
    rp.trans (tr (mfderiv STModel RModel u y w))
  have Tpos (z : M) (Z : z=x) (v : TVec z) (V : FutureCausal H.g H.timeDirection z v) :
      0<actualStationaryRealTangent (mfderiv STModel RModel u z v) := by
    subst z
    exact positive v V
  have W' : FutureCausal H.g H.timeDirection (f y) (mfderiv STModel STModel f y w) :=
    H.stationary_futureCausal (-t) y w W
  have P := Tpos (f y) R (mfderiv STModel STModel f y w) W'
  have ex : actualStationaryRealTangent (mfderiv STModel RModel u y w)=
      actualStationaryRealTangent (mfderiv STModel RModel u (f y) (mfderiv STModel STModel f y w)) :=
    rw'.symm.trans (congrArg (fun A : TVec y→L[ℝ] TangentSpace RModel (l (u y))=>
      actualStationaryRealTangent (A w)) hs)
  rwa [←ex] at P

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_affine_time_translates_original_temporality

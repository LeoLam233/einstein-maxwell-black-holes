import TOD6_OTHER_END_ACTUAL_ORDINARY_CUT_SIGN_NORMAL_AND_HESSIAN
import TOD6_OTHER_END_ACTUAL_NATIVE_JOINT_NORMAL_PRICE_INPUTS_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The ordinary branch has the exact positive unit-normal scale,
together with the physical tangent Hessian for the same written field.
The sign of the physical normal coefficient is retained in the Hessian. -/
theorem OriginalKIDEndContext.other_end_actual_ordinary_own_positive_scale_and_native_hessian
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x →
      ((l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
       (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) →
      ∃ F : SpaceModel → ℝ, ∃ v : SpaceModel, ∃ c n : ℝ,
        F x = 0 ∧ ContDiffAt ℝ ∞ F x ∧ 0 < c ∧
        otherEndWrittenConormalLength (fun y => (Q.endMetric y)⁻¹) F x = |n| ∧
        endMatrixPair (Q.endMetric x) v v = 1 ∧
        (∀ u, fderiv ℝ F x u = c*endMatrixPair (Q.endMetric x) u v) ∧
        (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ Q.raw.outside ↔ 0 < F y) ∧
        ∀ w u, fderiv ℝ F x w = 0 → fderiv ℝ F x u = 0 →
          fderiv ℝ (fderiv ℝ F) x w u -
            fderiv ℝ F x (normCutIntrinsicGamma Q.endMetric x w u) =
              endMatrixPair (Q.endSecond x) w u * n := by
  obtain ⟨R,hR,hS⟩ := Q.other_end_actual_ordinary_cut_same_sign_normal_and_hessian
  obtain ⟨R',_,_,_,hD⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  refine ⟨max R R',hR.trans (le_max_left _ _),?_⟩
  intro x hx l hX hL
  obtain ⟨f,v,c,n,hf,hCf,hc,hn,hv,hF,hSign,hH⟩ :=
    hS x ((le_max_left R R').trans_lt hx) l hX hL
  obtain ⟨hDet,_,hSym,_⟩ := hD x ((le_max_right R R').trans_lt hx)
  have hRead (u : SpaceModel) :
      fderiv ℝ f x u = c*endMatrixPair (Q.endMetric x) u v := by
    rw [hF,hSym v u]
  have hLen := other_end_actual_written_scale_is_absolute_same_ambient_normal
    (Q.endMetric x) (fun y => (Q.endMetric y)⁻¹) f x v c n hDet rfl hv hRead hn
  by_cases hp : 0 < c
  · exact ⟨f,v,c,n,hf,hCf,hp,hLen,hv,hRead,hSign,hH⟩
  · have hNeg : 0 < -c := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hc)
    have hMul (a b : SpaceModel) :
        endMatrixPair (Q.endMetric x) (-a) (-b) = endMatrixPair (Q.endMetric x) a b := by
      simp only [endMatrixPair,PiLp.neg_apply,mul_neg,neg_mul,neg_neg]
    have hMul' (u : SpaceModel) :
        endMatrixPair (Q.endMetric x) u (-v) = -endMatrixPair (Q.endMetric x) u v := by
      simp only [endMatrixPair,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    refine ⟨f,-v,-c,n,hf,hCf,hNeg,hLen,(hMul v v).trans hv,?_,hSign,hH⟩
    intro u
    rw [hRead,hMul',neg_mul_neg]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_ordinary_own_positive_scale_and_native_hessian

import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMAL_DERIVATIVES_NATIVE_SLOTS_R5
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_SPATIAL_CHRISTOFFEL_IS_EXACTLY_METRIC_COMPATIBLE
open Set Filter Function
open scoped Topology BigOperators ContDiff Matrix
namespace EMClassification
noncomputable section

/-- The conormal of either genuine sheet has its full Weingarten
pairing with every spatial test vector. There is no reciprocal small
angle term: a signed scale may be positive or negative and cancels. -/
theorem other_end_actual_one_signed_cut_sheet_pays_its_complete_covariant_normal_pairing
    (h : SpatialCov2) (f S : SpaceModel → ℝ) (V : SpaceModel → SpaceModel)
    (x t : SpaceModel) (K : SpaceModel →ₗ[ℝ] ℝ) (hS : S x≠0)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x) (hinv : IsUnit (h x).det)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ a b, endMatrixPair (h y) a b=endMatrixPair (h y) b a)
    (hV : DifferentiableAt ℝ V x) (hs : DifferentiableAt ℝ S x) (hf : ContDiffAt ℝ (1+1) f x)
    (hUnit : ∀ᶠ y in 𝓝 x, endMatrixPair (h y) (V y) (V y)=1)
    (hRow : ∀ u, ∀ᶠ y in 𝓝 x, fderiv ℝ f y u=S y*endMatrixPair (h y) (V y) u)
    (hHess : ∀ u, endMatrixPair (h x) (V x) u=0 →
      fderiv ℝ (fderiv ℝ f) x t u - fderiv ℝ f x (normCutIntrinsicGamma h x t u) = -(S x)*K u) :
    ∀ u, endMatrixPair (h x) (fderiv ℝ V x t+normCutIntrinsicGamma h x t (V x)) u =
      -K u + K (V x)*endMatrixPair (h x) (V x) u := by
  let q := V x
  let dq := fderiv ℝ V x t
  let Γ := normCutIntrinsicGamma h x t
  let B := otherEndCutBilinearWritten (h x)
  have hRead (a b : SpaceModel) : B a b=endMatrixPair (h x) a b := other_end_actual_cut_bilinear_written_reads_matrix _ _ _
  have hSym' (a b : SpaceModel) : B a b=B b a := (hRead a b).trans ((hSym.self_of_nhds a b).trans (hRead b a).symm)
  have hC (u : SpaceModel) :
      endMatrixPair (endMatrixDiff h x t) q u=B (Γ q) u + B q (Γ u) := by
    rw [hRead,hRead]
    exact other_end_actual_same_native_metric_and_christoffel_are_exactly_compatible h x hinv hh hSym t q u
  have hUnitq : B q q=1 := (hRead q q).trans hUnit.self_of_nhds
  have hOrth : B (dq+Γ q) q=0 := by
    have he := other_end_actual_written_unit_derivative_from_native_slots h V x t hh hV hUnit hSym.self_of_nhds
    change endMatrixPair (h x) dq q = -(endMatrixPair (endMatrixDiff h x t) q q)/2 at he
    rw [←hRead,hC,hSym' q (Γ q)] at he
    rw [map_add,_root_.add_apply]
    linarith only [he]
  have hTang (z : SpaceModel) (hz : B q z=0) : B (dq+Γ q) z = -K z := by
    have hH := hHess z ((hRead q z).symm.trans hz)
    have hDF := other_end_actual_written_row_derivative_from_native_slots h V S f x t z hh hV hs hf (hRow z)
    have hΓ := (hRow (Γ z)).self_of_nhds
    change fderiv ℝ (fderiv ℝ f) x t z = fderiv ℝ S x t * endMatrixPair (h x) q z +
      S x*(endMatrixPair (endMatrixDiff h x t) q z + endMatrixPair (h x) dq z) at hDF
    change fderiv ℝ f x (Γ z)=S x*endMatrixPair (h x) q (Γ z) at hΓ
    change fderiv ℝ (fderiv ℝ f) x t z - fderiv ℝ f x (Γ z) = _ at hH
    have hMul : S x * (B (dq+Γ q) z) = S x*(-K z) := by
      calc
        _ = fderiv ℝ (fderiv ℝ f) x t z - fderiv ℝ f x (Γ z) := by
          rw [hDF,hΓ,←hRead,←hRead,←hRead,hz,hC,map_add,_root_.add_apply]
          ring
        _ = _ := by rw [hH]; ring
    exact mul_left_cancel₀ hS hMul
  intro u
  let b := B q u
  let z := u-b • q
  have h0 : B q z=0 := by simp [z,b,hUnitq]
  have hEq := hTang z h0
  change B (dq+Γ q) (u-b • q) = -K (u-b • q) at hEq
  simp only [map_sub,map_smul,smul_eq_mul,hOrth,mul_zero,sub_zero] at hEq
  rw [←hRead,←hRead]
  change B (dq+Γ q) u = -K u+K q*b
  linarith only [hEq,mul_comm b (K q)]

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_signed_cut_sheet_pays_its_complete_covariant_normal_pairing

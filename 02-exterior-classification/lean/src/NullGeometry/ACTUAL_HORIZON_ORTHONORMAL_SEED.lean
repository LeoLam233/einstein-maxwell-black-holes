import TOD2_NORM_ORIGINAL_ADAPTED_FRAME_R4
import TOD6_HORIZON_LORENTZ_FRAME_SQUARE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A source chart Lorentz frame with any prescribed unit
timelike axis, in particular the normalized physical direction. -/
theorem actual_horizon_orthonormal_seed (p : M) (N : SpaceTimeModel)
    (hN : chartB (coordTensor H.g p) (extChartAt STModel p p) N N = -1) :
    let B := chartB (coordTensor H.g p) (extChartAt STModel p p)
    ∃ e : Fin 3 → SpaceTimeModel, (∀ i, B N (e i) = 0) ∧
      ∀ i j, B (e i) (e j) = if i=j then 1 else 0 := by
  let E := extChartAt STModel p
  let B := chartB (coordTensor H.g p) (E p)
  obtain ⟨P,Pflat⟩ := chronologyActualCenterLorentzFrame H.g H.lorentz p
  have written (a b : SpaceTimeModel) : B a b =
      normLorentzPair (normPackLorentz (P a)) (normPackLorentz (P b)) := by
    have q := Pflat (P a) (P b)
    change H.g (E.symm (E p)) (mfderiv _ _ E.symm (E p) (P.symm (P a)))
      (mfderiv _ _ E.symm (E p) (P.symm (P b))) = _ at q
    unfold B
    rw [chartB_physical H.g p]
    simpa only [P.symm_apply_apply,normLorentzPair,normPackLorentz,neg_mul] using q
  let n := normPackLorentz (P N)
  obtain ⟨z,hz,hzz⟩ := norm_model_adapted_frame n ((written N N).symm.trans hN)
  let Z (i : Fin 3) := P.symm (normUnpackLorentz (z i))
  have pack (i : Fin 3) : normPackLorentz (P (Z i)) = z i := by
    rw [show P (Z i) = normUnpackLorentz (z i) from P.apply_symm_apply _,norm_unpack_then_pack]
  refine ⟨Z,fun i => ?_,fun i j => ?_⟩
  · rw [written,pack]
    exact hz i
  · rw [written,pack,pack]
    exact hzz i j

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_orthonormal_seed


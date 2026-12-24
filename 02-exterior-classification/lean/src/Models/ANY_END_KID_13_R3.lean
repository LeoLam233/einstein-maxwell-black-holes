import TOD2_NORM_ORIGINAL_ADAPTED_FRAME_R4
import TOD2_ANY_END_KID_12_R3

import TOD2_NORM_ADAPTED_LORENTZ_MODEL_R3
import TOD2_NORM_ACTUAL_CUT_SHAPE_R2
import TOD2_NORM_AF_INVERSE_R2
import TOD2_NORM_PHYSICAL_FRAME_MATRICES_R3
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

/-! The pointwise orthonormal contraction frame for the actual
initial data keeps the given physical normal and the actual
cut tangents. Its tangent coefficients have one far-end bound. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def anyEnd_normPackLorentz (v : F) : NormLorentzPair := (v 0,fun i=>v i.succ)

def anyEnd_normUnpackLorentz (v : NormLorentzPair) : F := WithLp.toLp 2 (Fin.cases v.1 v.2)

theorem anyEnd_norm_unpack_then_pack (v : NormLorentzPair) : anyEnd_normPackLorentz (anyEnd_normUnpackLorentz v)=v := rfl

theorem anyEnd_norm_cut_adapted_orthonormal_for_same_physical_metric
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N : F)
    (P : F≃L[ℝ]F)
    (flat : ∀v w,chartB G (j x) v w=normLorentzPair (anyEnd_normPackLorentz (P v)) (anyEnd_normPackLorentz (P w)))
    (unit : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N ((fderiv ℝ j x) u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (close : ∀i k,|h x i k-(if i=k then 1 else 0)|≤1/6) :
    ∃u:Ix3→E,(∀i,‖u i‖≤2) ∧
      ∀a b,chartB G (j x) (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) a)
        (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) b)=normDFrame a b := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let n := anyEnd_normPackLorentz (P N)
  have n0 : normLorentzPair n n= -1 := (flat N N).symm.trans unit
  obtain ⟨z,hz,hzz⟩ := norm_model_adapted_frame n n0
  let Z (i : Ix3) := P.symm (anyEnd_normUnpackLorentz (z i))
  have pack (i : Ix3) : anyEnd_normPackLorentz (P (Z i))=z i := by
    rw [show P (Z i)=anyEnd_normUnpackLorentz (z i) from P.apply_symm_apply _,anyEnd_norm_unpack_then_pack]
  have Normal (i : Ix3) : g N (Z i)=0 := by
    change chartB G (j x) N (Z i)=0
    rw [flat,pack]
    exact hz i
  have Zz (i k : Ix3) : g (Z i) (Z k)=(if i=k then 1 else 0) := by
    change chartB G (j x) (Z i) (Z k)=_
    rw [flat,pack,pack]
    exact hzz i k
  have m := original_af_small_matrix_coercive (h x) close
  have inv := norm_original_cut_metric_det_unit_of_coercive (h x) m
  have inj := norm_cut_immersion_injective_from_induced_det G j h x eh inv
  have surj (i : Ix3) : ∃u:E,Z i=J u := by
    obtain ⟨c,u,e⟩ := norm_original_normal_tangent_span g N J unit orth inj (Z i)
    have q := Normal i
    rw [e,map_add,map_smul,smul_eq_mul,unit,orth,add_zero] at q
    have c0 : c=0 := by linarith only [q]
    exact ⟨u,by rw [e,c0,zero_smul,zero_add]⟩
  choose u hu using surj
  have near (i : Ix3) : ‖u i‖≤2 := by
    have g₀ : endMatrixPair (h x) (u i) (u i)=1 := by
      rw [norm_cut_true_metric_all_slots G j h x (u i) (u i) eh,←hu i]
      simpa only [ite_true] using Zz i i
    have q := m (fun k=>u i k)
    change (1/2)*(∑k,(u i k)^2)≤endMatrixPair (h x) (u i) (u i) at q
    rw [g₀,←EuclideanSpace.real_norm_sq_eq] at q
    exact le_of_sq_le_sq (by nlinarith only [q] : ‖u i‖^2≤(2:ℝ)^2) (by norm_num)
  refine ⟨u,near,?_⟩
  intro i k
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) k
    · simpa [normDFrame,normFrameSign] using unit
    · have hin : (0:Ix4)≠b.succ := (Fin.succ_ne_zero b).symm
      simpa [normDFrame,normFrameSign,Matrix.diagonal_apply,hin] using orth (u b)
  · refine Fin.cases ?_ (fun b=>?_) k
    · have e : g (J (u a)) N=g N (J (u a)) := by
        rw [show g (J (u a)) N=normLorentzPair (anyEnd_normPackLorentz (P (J (u a)))) n from flat _ _,
          show g N (J (u a))=normLorentzPair n (anyEnd_normPackLorentz (P (J (u a)))) from flat _ _]
        unfold normLorentzPair
        simp only [mul_comm]
        ring
      have q := e.trans (orth (u a))
      simpa [normDFrame,normFrameSign,Matrix.diagonal_apply,Fin.succ_ne_zero] using q
    · have q : g (J (u a)) (J (u b))=(if a=b then 1 else 0) := by rw [←hu a,←hu b];exact Zz a b
      simpa [normDFrame,normFrameSign,Matrix.diagonal_apply,Fin.succ_ne_zero] using q

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_cut_has_actual_adapted_frame
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (x : E) (hx : H.R<‖x‖)
    (close : ∀i k,|H.endMetric x i k-(if i=k then 1 else 0)|≤1/6) :
    let p := H.selectedEnd.ι x
    let j := H.endMap p
    let N := H.normOriginalEndNormalWritten p x
    ∃u:Ix3→E,(∀i,‖u i‖≤2) ∧
      ∀a b,chartB (coordTensor H.raw.g p) (j x) (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) a)
        (Fin.cases N (fun i=>(fderiv ℝ j x) (u i)) b)=normDFrame a b := by
  intro p j N
  let e := extChartAt STModel p
  have hsrc : p∈e.source := mem_extChartAt_source p
  obtain ⟨P,Pflat⟩ := chronologyActualCenterLorentzFrame H.raw.g H.raw.lorentz p
  have written (a b : F) : chartB (coordTensor H.raw.g p) (j x) a b=
      normLorentzPair (anyEnd_normPackLorentz (P a)) (anyEnd_normPackLorentz (P b)) := by
    change chartB (coordTensor H.raw.g p) (e p) a b = _
    have q := Pflat (P a) (P b)
    change H.raw.g (e.symm (e p)) (mfderiv _ _ e.symm (e p) (P.symm (P a)))
      (mfderiv _ _ e.symm (e p) (P.symm (P b)))=_ at q
    rw [chartB_physical H.raw.g p]
    simpa only [P.symm_apply_apply,normLorentzPair,anyEnd_normPackLorentz,neg_mul] using q
  have HH := H.norm_same_written_end_normal_unit_and_ortho p hx hsrc
  exact anyEnd_norm_cut_adapted_orthonormal_for_same_physical_metric _ j H.endMetric x N P written
    HH.1 HH.2 (Filter.Eventually.self_of_nhds (H.endMetric_germ p hx hsrc)) close

end
end EMClassification
#print axioms EMClassification.anyEnd_norm_cut_adapted_orthonormal_for_same_physical_metric
#print axioms EMClassification.OriginalKIDEndContext.norm_original_cut_has_actual_adapted_frame



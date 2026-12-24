
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_BL_MODEL_READS_TRUE_FIVE_SLOTS_R5
import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_ORIENTATION_DETERMINANT_COCYCLE_R4
import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2

/-! The arbitrary positive frame selected by the public KN Hodge
formula has the genuine determinant sign relative to any other
positive frame, using the five true stationary/spherical columns. -/
namespace EMClassification.KNConverse
open Set Function Matrix ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1890000
local notation "E" => SpaceTimeModel
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualPublicRelativeFrameMatrix (x:KNCarrier)
    (B C:E≃L[ℝ]TangentSpace KNLocalModel x) : Mat4 :=
  fun i j=>B.symm (C (eAxis j)) i

theorem kn_actual_public_product_orientation_relative_frame_matrix
    (x:KNCarrier) (B C:E≃L[ℝ]TangentSpace KNLocalModel x) :
    productOrientation x C=productOrientation x B*(knActualPublicRelativeFrameMatrix x B C).det := by
  let T:=TangentSpace KNLocalModel x
  let J:=knActualPublicRelativeFrameMatrix x B C
  let b:=fun i:Ix4=>KNslots x (B (eAxis i))
  let c:=fun i:Ix4=>KNslots x (C (eAxis i))
  let v:=fun i:Ix3=>fun j:Ix4=>(b j).2.2 i
  let w:=fun i:Ix3=>fun j:Ix4=>(c j).2.2 i
  let n:Spatial:=fun i=>x.2.2.val i
  let L (k:Fin 5):T→L[ℝ]ℝ:=mfderiv KNLocalModel RModel (actualPublishedKNSlotObservations k) x
  have D (k:Fin 5) (i:Ix4) :
      L k (C (eAxis i))=∑j:Ix4,L k (B (eAxis j))*J j i := by
    let u:=B.symm (C (eAxis i))
    have S : C (eAxis i)=∑j:Ix4,u j • B (eAxis j):=by
      have K : C (eAxis i)=B u:=(B.apply_symm_apply _).symm
      refine K.trans ?_
      conv_lhs=>rw [←sum_smul_eAxis u]
      simp only [map_sum,map_smul]
    rw [S,map_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    rw [map_smul]
    change u j*L k (B (eAxis j))=L k (B (eAxis j))*u j
    ring
  have Q (u:T) :
      (KNslots x u).1=L 0 u ∧ (KNslots x u).2.1=L 1 u∧
      ∀a:Ix3,(KNslots x u).2.2 a=L a.succ.succ u:=
    kn_actual_published_five_observations_own_exact_KNslots x u
  have A₀ (i:Ix4):(c i).1=∑j:Ix4,(b j).1*J j i:=
    (Q _).1.trans ((D 0 i).trans (Finset.sum_congr rfl
      (fun j _=>congrArg (fun y:ℝ=>y*J j i) (Q (B (eAxis j))).1.symm)))
  have A₁ (i:Ix4):(c i).2.1=∑j:Ix4,(b j).2.1*J j i:=
    (Q _).2.1.trans ((D 1 i).trans (Finset.sum_congr rfl
      (fun j _=>congrArg (fun y:ℝ=>y*J j i) (Q (B (eAxis j))).2.1.symm)))
  have A₂ (a:Ix3) (i:Ix4):w a i=∑j:Ix4,v a j*J j i:=
    ((Q _).2.2 a).trans ((D a.succ.succ i).trans (Finset.sum_congr rfl
      (fun j _=>congrArg (fun y:ℝ=>y*J j i) ((Q (B (eAxis j))).2.2 a).symm)))
  change knActualAlternatingProductVolume n (fun i=>(c i).1) (fun i=>(c i).2.1) w=
    knActualAlternatingProductVolume n (fun i=>(b i).1) (fun i=>(b i).2.1) v*J.det
  apply kn_actual_true_product_orientation_changes_by_real_det
  intro a d
  ext p i
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun p=>Fin.cases ?_ (fun p=>Fin.cases ?_ (fun p=>Fin.cases ?_ (fun o=>Fin.elim0 o) p) p) p) p
  · exact A₀ i
  · exact A₁ i
  · exact A₂ a i
  · exact A₂ d i

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_public_product_orientation_relative_frame_matrix

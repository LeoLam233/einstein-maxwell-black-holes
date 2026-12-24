import integration_tod3.RestActualSpatialSectionFrame
import TOD4_CORNER_ACTUAL_S1_SIGNED_SINGLE_FAR_BRANCH_VALUE_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod3.RestHarmonic Tod3.SpinClifford Matrix
open scoped Matrix BigOperators
private def originalSignFourBlock (a:ℝ)(w:SpaceModel)(h:SpaceModel→L[ℝ]ℝ)(J:SpinRealMatrix):Matrix Ix4 Ix4 ℝ:=
  Matrix.of (fun i j=>Fin.cases (Fin.cases a (fun b:Ix3=>w b) i)
    (fun b:Ix3=>Fin.cases (h (endUnitAxis b)) (fun c:Ix3=>J c b) i) j)
private theorem originalSignFourBlock_triangular (a:ℝ)(w:SpaceModel)(h:SpaceModel→L[ℝ]ℝ)(J:SpinRealMatrix):
    (originalSignFourBlock a 0 h J).det=a*J.det ∧ (originalSignFourBlock a w 0 J).det=a*J.det:=by
  have lo:(originalSignFourBlock a 0 h J).submatrix Fin.succ Fin.succ=J:=by ext i j;rfl
  have up:(originalSignFourBlock a w 0 J).submatrix Fin.succ Fin.succ=J:=by ext i j;rfl
  have l0:(originalSignFourBlock a 0 h J) 0 0=a:=rfl
  have u0:(originalSignFourBlock a w 0 J) 0 0=a:=rfl
  have lower(i:Ix3):(originalSignFourBlock a 0 h J) i.succ 0=0:=rfl
  have upper(i:Ix3):(originalSignFourBlock a w 0 J) 0 i.succ=0:=rfl
  constructor
  · rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,l0,lower,Fin.succAbove_zero,lo,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  · rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,u0,upper,Fin.succAbove_zero,up,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

private theorem originalSignWrittenExpansion (P:SpaceModel→L[ℝ]SpaceTimeModel)(v:SpaceModel)(i:Ix4):
    P v i=∑k:Ix3,P (endUnitAxis k) i*v k:=by
  let B:SpaceModel→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix4=>ℝ) i).comp P
  have eq:=congrArg B (sum_smul_endUnitAxis v)
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  calc
    _=∑k:Ix3,v k*P (endUnitAxis k) i:=eq.symm
    _=_:=Finset.sum_congr rfl (fun k _=>mul_comm _ _)

private theorem originalSignFourFrame_composition (T V:SpaceTimeModel)(Q P:SpaceModel→L[ℝ]SpaceTimeModel)
    (a:ℝ)(w:SpaceModel)(h:SpaceModel→L[ℝ]ℝ)(J:SpaceModel→L[ℝ]SpaceModel)
    (one:V=a • T+Q w)(three:∀v,P v=h v • T+Q (J v)):
    restMassActualSectionFrame V P=restMassActualSectionFrame T Q*originalSignFourBlock a w h (actualSpatialTransferMatrix J):=by
  ext i j
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun b:Ix3=>?_) j
  · rw [Fin.sum_univ_succ]
    change V i=T i*a+∑k:Ix3,Q (endUnitAxis k) i*w k
    rw [one]
    change a*T i+Q w i=_
    rw [originalSignWrittenExpansion Q w i,mul_comm a]
  · rw [Fin.sum_univ_succ]
    change P (endUnitAxis b) i=T i*h (endUnitAxis b)+∑k:Ix3,Q (endUnitAxis k) i*actualSpatialTransferMatrix J k b
    rw [three]
    change h (endUnitAxis b)*T i+Q (J (endUnitAxis b)) i=_
    simp_rw [actual_spatial_transfer_axis]
    rw [originalSignWrittenExpansion Q (J (endUnitAxis b)) i,mul_comm (h (endUnitAxis b))]

/-- Original oriented source columns need the future observer, which does not
vanish, not the stationary T, which can be tangent to the section. The real
product splitting supplies h as its time-row and J as its actual orbit
Jacobian. Those time components cancel with their exact signs. In particular
the projection can have critical points, and its determinant is then zero
precisely when the original stationary vector is tangent. -/
theorem originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign
    (V T:SpaceTimeModel)(P Q:SpaceModel→L[ℝ]SpaceTimeModel)(ℓ:SpaceTimeModel→L[ℝ]ℝ)
    (h:SpaceModel→L[ℝ]ℝ)(J:SpaceModel→L[ℝ]SpaceModel)(pv:0<ℓ V)
    (rank:Injective P)(tangent:∀x,ℓ (P x)=0)(product:∀v,P v=h v • T+Q (J v)):
    let A:=(restMassActualSectionFrame V P).det
    let B:=(restMassActualSectionFrame T Q).det
    let d:=(actualSpatialTransferMatrix J).det
    A≠0 ∧ (ℓ T/ℓ V)*A=B*d ∧ (B≠0→(d=0↔ℓ T=0)) ∧ (0<A*B→0<ℓ T→0<d):=by
  classical
  intro A B d
  let R:ℝ×SpaceModel→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.fst ℝ ℝ SpaceModel).smulRight V+P.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have inj:Injective R:=by
    intro u v eq
    have k:=congrArg ℓ eq
    change ℓ (u.1 • V+P u.2)=ℓ (v.1 • V+P v.2) at k
    simp only [map_add,map_smul,smul_eq_mul,tangent,add_zero] at k
    have a:u.1=v.1:=mul_right_cancel₀ pv.ne' k
    change u.1 • V+P u.2=v.1 • V+P v.2 at eq
    rw [a] at eq
    exact Prod.ext a (rank (add_left_cancel eq))
  have dim:Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel:=by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨⟨b,w⟩,tw⟩:=((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=R.toLinearMap) dim).mp inj) T
  change b • V+P w=T at tw
  have ratio:b=ℓ T/ℓ V:=by
    apply (eq_div_iff pv.ne').mpr
    simpa only [map_add,map_smul,smul_eq_mul,tangent,add_zero] using congrArg ℓ tw
  let M0:=restMassActualSectionFrame V P
  let coords:=fun u:Ix4→ℝ=>(u 0,WithLp.toLp 2 (fun j:Ix3=>u j.succ))
  have read(u:Ix4→ℝ):M0 *ᵥ u=fun i=>(R (coords u)) i:=by
    funext i
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    change V i*u 0+(∑j:Ix3,P (endUnitAxis j) i*u j.succ)=u 0*V i+P (coords u).2 i
    rw [originalSignWrittenExpansion P (coords u).2 i]
    exact congrArg (fun a:ℝ=>a+∑j:Ix3,P (endUnitAxis j) i*u j.succ) (mul_comm (V i) (u 0))
  have inv:Injective M0.mulVec:=by
    intro x y e
    change M0 *ᵥ x=M0 *ᵥ y at e
    rw [read,read] at e
    have c:coords x=coords y:=inj (PiLp.ext (congrFun e))
    funext i
    refine Fin.cases (congrArg Prod.fst c) (fun j=>congrArg (fun a:ℝ×SpaceModel=>a.2 j) c) i
  have nz:A≠0:=isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M0).mp (Matrix.mulVec_injective_iff_isUnit.mp inv))
  let I:=ContinuousLinearMap.id ℝ SpaceModel
  have idmat:actualSpatialTransferMatrix I=(1:SpinRealMatrix):=by
    ext i j
    rw [actual_spatial_transfer_axis,Matrix.one_apply]
    change (endUnitAxis j) i=_
    simp [endUnitAxis,eq_comm]
  have c0:=originalSignFourFrame_composition V T P P b w 0 I tw.symm (fun v=>by simp [I])
  have e0:=congrArg Matrix.det c0
  rw [Matrix.det_mul,(originalSignFourBlock_triangular b w 0 _).2,idmat,Matrix.det_one,mul_one] at e0
  have c1:=originalSignFourFrame_composition T T Q P 1 0 h J (by rw [one_smul,map_zero,add_zero]) product
  have e1:=congrArg Matrix.det c1
  rw [Matrix.det_mul,(originalSignFourBlock_triangular 1 0 h _).1,one_mul] at e1
  have eq:(ℓ T/ℓ V)*A=B*d:=by rw [←ratio,mul_comm b];exact e0.symm.trans e1
  refine ⟨nz,eq,?_,?_⟩
  · intro bn
    constructor
    · intro zd
      have f:(ℓ T/ℓ V)*A=0:=by simpa only [zd,mul_zero] using eq
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp f).resolve_right nz)).resolve_right pv.ne'
    · intro lt0
      have f:B*d=0:=by simpa only [lt0,zero_div,zero_mul] using eq.symm
      exact (mul_eq_zero.mp f).resolve_left bn
  · intro sign pt
    have r:0<ℓ T/ℓ V:=div_pos pt pv
    have bn:B≠0:=fun bz=>by rw [bz,mul_zero] at sign;exact (lt_irrefl 0 sign)
    have pos:0<A/B:=by
      rcases mul_pos_iff.mp sign with h|h
      · exact div_pos h.1 h.2
      · exact div_pos_of_neg_of_neg h.1 h.2
    have exactD:d=(ℓ T/ℓ V)*(A/B):=by
      rw [←mul_div_assoc]
      apply (eq_div_iff bn).mpr
      exact (mul_comm d B).trans eq.symm
    rw [exactD]
    exact mul_pos r pos
end
end EMClassification
#print axioms EMClassification.originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign

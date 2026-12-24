import C30RSeatSpin.OriginalPhysicalTheSameFiniteGaussSwitchUsesOnlyItsActualFourBilinearFieldsAtTheUnchangedSeamR3

namespace EMClassification.Tod4
open Set Matrix Tod3.Recovery Tod3.SpinClifford Tod3.SpinEnd Tod3.C30RSeatFlux Tod3.RestHarmonic
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- The same two complex pullbacks as the two original Maxwell fields in
the clock-free chart (Re and Im are the true Faraday and dual rows). -/
def c30rTod6FiniteHorizontalComplexPair (U φ:ℂ)(C:Ix4→ChartBilinear)
    (v w:E)(pair:Fin 2):ℂ:=
  let b:= -(star U/(2*U))*knActualComplexPhysicalTwoRead (C 2) (C 3) v w
  if pair=0 then star U*knActualComplexPhysicalTwoRead (C 0) (C 1) v w-φ*b else b

/-- Electric minus interior-product and magnetic minus interior-product
in a single oriented horizontal chart; the two signs are the ones in
the actual horizontal Hodge formulas. -/
def c30rTod6FiniteHorizontalMaxwellVector (hand:ℝ)(h:SpinRealMatrix)
    (field:Ix3→Ix3→ℂ)(electric:Bool):Tangent:=
  fun i=>hand*restActualSpatialCyclicDensity
    (fun a b=>if electric then (field a b).im else -(field a b).re) i/Real.sqrt h.det

private theorem expandRightOT (R:ChartBilinear)(J:V→L[ℝ]E)(z:E)(w:V):
    R z (J w)=∑i:Ix3,w i*R z (J (endUnitAxis i)):=by
  calc
    _=R z (J (∑i:Ix3,w i • endUnitAxis i)):=
      congrArg (fun u:V=>R z (J u)) (sum_smul_endUnitAxis w).symm
    _=_:=by simp only [map_sum,map_smul,smul_eq_mul]

private theorem onlyNormalOT (A:SpinRealMatrix)(v:Tangent)
    (eq:∀a:Fin 2,A 0 a.succ=0)(zero:∀a:Fin 2,v a.succ=0)(w:Tangent)(hw:w 0=0):
    ∑i:Ix3,∑j:Ix3,v i*A i j*w j=0:=by
  rw [Fin.sum_univ_succ]
  simp only [zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Fin.sum_univ_succ,hw,mul_zero,zero_add]
  simp [eq]

/-- At a real finite face take the registered four unrotated forms,
the original ADM phase and Coulomb potentials, the actual written
Gram, and the same rank on each section tangent. The true two Maxwell
fields are both normal (both hands); the lifted curvature is normal.
The original raised stationary shift and its raised curvature on the
shift are tangent. None of these statements divides by the lapse. -/
theorem c30rTod6_the_original_four_mixed_zero_rows_in_the_same_true_finite_Gram_force_both_actual_Maxwell_pairs_and_the_curvature_normal_and_both_raised_shifts_tangent
    (B:ChartBilinear)(T:E)(J:V→L[ℝ]E)(ell:V→L[ℝ]ℝ)(scale:ℝ)(sp:0<scale)
    (radial:∀w:V,ell w=scale*w 0)(T₀:V)(tRead:T=J T₀)(tangent:ell T₀=0)
    (raw:Ix4→ChartBilinear)(α θ ea eb hand:ℝ)(U φ:ℂ)
    (dp:0<Complex.normSq U)(qp:0<1+B T T)(sym:∀z v,B z v=B v z):
    let D:=Complex.normSq U
    let R:=actualNativeFiniteFaceRankMetric B T D 1
    let h:=actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
    let L:=(actualNativeFiniteFaceTangentialRank B T 1).comp J
    let S:=ell.ker.map J.toLinearMap
    let C:=actualFiniteSignedPhaseAndADMCorrectedInputs raw α θ ea eb
    let field:=fun a i j=>c30rTod6FiniteHorizontalComplexPair U φ C (L (endUnitAxis i)) (L (endUnitAxis j)) a
    let maxwell:=fun a m=>c30rTod6FiniteHorizontalMaxwellVector hand h (field a) m
    let curv:SpinRealMatrix:=fun i j=> -(2*Complex.normSq U/(1+B T T))*
       ((field 1 i j).re+(φ/U).re*(field 0 i j).re+(φ/U).im*(field 0 i j).im)
    let c:Tangent:=fun i=>hand*restActualSpatialCyclicDensity curv i/Real.sqrt h.det
    let b:Tangent:=fun i=>B T (J (endUnitAxis i))/(1+B T T)
    let X:=h⁻¹ *ᵥ b
    let Z:=h⁻¹ *ᵥ (curv *ᵥ X)
    (∀v:V,v≠0→0<R (J v) (J v)) →
    (∀a:Fin 2,h 0 a.succ=0) →
    (∀i n v,(∀u∈S,B n u=0) → v∈S → raw i n v=0) →
    (∀(i:Ix4)(j:Fin 2),C i (L (endUnitAxis j.succ)) (L (endUnitAxis 0))=
       -C i (L (endUnitAxis 0)) (L (endUnitAxis j.succ))) →
    (∀a:Fin 2,∀m:Bool,∀w:Tangent,w 0=0→∑i:Ix3,∑j:Ix3,maxwell a m i*h i j*w j=0) ∧
    (∀w:Tangent,w 0=0→∑i:Ix3,∑j:Ix3,c i*h i j*w j=0) ∧ X 0=0 ∧ Z 0=0:=by
  classical
  intro D R h L S C field maxwell curv c b X Z pos cross mix alt
  let e:=endUnitAxis (0:Ix3)
  have not0: e≠0:=by
    intro h
    have z:=congrArg (fun w:V=>w 0) h
    change (1:ℝ)=0 at z
    norm_num at z
  have h00:0<h 0 0:=pos e not0
  have symR:=actual_native_the_same_finite_face_rank_metric_is_symmetric B T D 1 sym
  have rankOrth(w:V)(hw:w 0=0):R (J e) (J w)=0:=by
    rw [expandRightOT R J (J e) w,Fin.sum_univ_succ,hw,zero_mul,zero_add]
    apply Finset.sum_eq_zero
    intro k _
    change w k.succ*h 0 k.succ=0
    rw [cross,mul_zero]
  have ts:T∈S:=⟨T₀,tangent,tRead.symm⟩
  have nz:1+1*B T T≠0:=by simpa only [one_mul] using qp.ne'
  have orth:∀v∈S,R (J e) v=0:=by
    rintro v ⟨w,hw,rfl⟩
    have hz:ell w=0:=hw
    rw [radial] at hz
    exact rankOrth w ((mul_eq_zero.mp hz).resolve_left sp.ne')
  have inside(a:Fin 2):J (endUnitAxis a.succ)∈S:=by
    refine ⟨endUnitAxis a.succ,?_,rfl⟩
    change ell (endUnitAxis a.succ)=0
    rw [radial];simp [endUnitAxis,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero a)]
  have rawZero (i:Ix4)(a:Fin 2):raw i (L e) (L (endUnitAxis a.succ))=0:=
    actual_native_the_real_section_rank_keeps_each_original_face_mixed_zero_for_the_same_true_normal_and_every_real_angle_tangent
      B (raw i) T (J e) D 1 dp nz S ts sym orth (mix i) _ (inside a)
  have corrected (i:Ix4)(a:Fin 2):C i (L e) (L (endUnitAxis a.succ))=0:=by
    change actualFiniteSignedPhaseAndADMCorrectedInputs raw α θ ea eb i (L e) (L (endUnitAxis a.succ))=0
    rw [the_same_true_finite_four_phase_and_ADM_slots_are_an_explicit_linear_combination_of_the_original_four_unrotated_forms]
    simp only [rawZero,mul_zero,Finset.sum_const_zero]
  have rev(i:Ix4)(a:Fin 2):C i (L (endUnitAxis a.succ)) (L e)=0:=
    (alt i a).trans (by change -C i (L e) (L (endUnitAxis a.succ))=0;rw [corrected,neg_zero])
  have cz(a:Fin 2)(j:Fin 2):field a 0 j.succ=0 ∧ field a j.succ 0=0:=by
    change c30rTod6FiniteHorizontalComplexPair U φ C (L e) (L (endUnitAxis j.succ)) a=0 ∧
      c30rTod6FiniteHorizontalComplexPair U φ C (L (endUnitAxis j.succ)) (L e) a=0
    have zz : (⟨0,0⟩:ℂ)=0 := rfl
    by_cases hh:a=0 <;> simp [c30rTod6FiniteHorizontalComplexPair,knActualComplexPhysicalTwoRead,corrected,rev,hh,zz]
  have Fzero(a:Fin 2)(m:Bool)(j:Fin 2):maxwell a m j.succ=0:=by
    have u₁ : field a (2:Ix3) 0=0 := (cz a 1).2
    have u₂ : field a (0:Ix3) 1=0 := (cz a 0).1
    fin_cases j <;> cases m <;>
      simp [maxwell,c30rTod6FiniteHorizontalMaxwellVector,restActualSpatialCyclicDensity,
        actualSpatialNext,actualSpatialPrev,u₁,u₂]
  have Ωzero(j:Fin 2):curv 0 j.succ=0 ∧ curv j.succ 0=0:=by
    simp [curv,(cz 0 j).1,(cz 1 j).1,(cz 0 j).2,(cz 1 j).2]
  have cZero(j:Fin 2):c j.succ=0:=by
    have u₁ : curv (2:Ix3) 0=0 := (Ωzero 1).2
    have u₂ : curv (0:Ix3) 1=0 := (Ωzero 0).1
    fin_cases j <;> simp [c,restActualSpatialCyclicDensity,actualSpatialNext,actualSpatialPrev,u₁,u₂]
  have pd(v:Tangent)(vn:v≠0):0<spinPhysicalQuadratic h v:=by
    let w:V:=WithLp.toLp 2 v
    have wn:w≠0:=fun hw=>vn (congrArg (fun u:V=>u.ofLp) hw)
    exact (pos w wn).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J w)
  have unit:IsUnit h.det:=actual_native_spin_h_det_unit h (fun _ _=>symR _ _) pd
  have axisRaise(v:Tangent)(vn:v 0=0):(h⁻¹ *ᵥ v) 0=0:=by
    let y:=h⁻¹ *ᵥ v
    have hy:h *ᵥ y=v:=by
      dsimp only [y];rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
    have eq:=congrFun hy 0
    change (∑i:Ix3,h 0 i*y i)=v 0 at eq
    rw [Fin.sum_univ_succ,vn] at eq
    simp only [cross,zero_mul,Finset.sum_const_zero,add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left h00.ne'
  have bZero:b 0=0:=by
    have oR:R T (J e)=0:=(symR _ _).trans (orth T ts)
    have oB:=actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector B T (J e) D 1 nz
    rw [oR] at oB
    have t0:B T (J e)=0:=(mul_eq_zero.mp oB.symm).resolve_left (div_ne_zero dp.ne' (pow_ne_zero _ nz))
    change B T (J e)/(1+B T T)=0
    rw [t0,zero_div]
  have xt:X 0=0:=axisRaise b bZero
  have oz:(curv *ᵥ X) 0=0:=by
    change (∑j:Ix3,curv 0 j*X j)=0
    rw [Fin.sum_univ_succ,xt,mul_zero,zero_add]
    exact Finset.sum_eq_zero (fun j _=>by rw [(Ωzero j).1,zero_mul])
  exact ⟨fun a m=>onlyNormalOT h (maxwell a m) cross (Fzero a m),
     onlyNormalOT h c cross cZero,xt,axisRaise _ oz⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_four_mixed_zero_rows_in_the_same_true_finite_Gram_force_both_actual_Maxwell_pairs_and_the_curvature_normal_and_both_raised_shifts_tangent

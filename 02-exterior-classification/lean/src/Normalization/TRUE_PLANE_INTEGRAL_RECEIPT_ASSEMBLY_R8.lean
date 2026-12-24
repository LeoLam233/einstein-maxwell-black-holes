import TOD2_NORM_TRUE_NULL_FIELD_RECEIPT_CONTRADICTION_R3
import TOD2_NORM_TRUE_PLANE_P_SHADOW_BUDGET_R2
import TOD2_NORM_REAL_PLANE_D_ABSORPTION_COEFFICIENTS_R3
import TOD2_NORM_SAME_GRAPH_MAXWELL_U_CLOSED_BUDGET_R5
import TOD2_NORM_ACTUAL_FINAL_STOKES_FROM_PHYSICAL_METRICS_R8
import TOD2_NORM_ACTUAL_PLANAR_A_BUDGET_FROM_SAME_CURL_R3

/-! Consume one plane's measured geometric and Maxwell
rows and build the actual upper/lower Stokes receipt for
that very plane. The constants are chosen before the
height; all square integrals follow from the true rates. -/
namespace EMClassification
open Set Filter Function Matrix Tod4 MeasureTheory
open scoped Topology ContDiff Matrix ComplexConjugate
noncomputable section
set_option maxRecDepth 4990
set_option maxHeartbeats 4950000
local notation "X" => NormPlane

theorem norm_true_plane_measured_rows_produce_Stokes_receipt
    (K:ℝ) (k:1≤K) :
    ∃L≥1,∀(Z δ:ℝ),1≤Z→0<δ→δ≤2→
      4*K*Z^(-δ:ℝ)≤1→8*(K*Z^(-δ/2:ℝ))^2≤1→
      ∀(f D G:X→ℝ) (A ell:X→X) (C:X→TransverseMatrix)
        (form:SectionCovector X) (φ:X→ℂ),
      ContDiff ℝ 2 f→ContDiff ℝ 1 D→ContDiff ℝ 1 G→ContDiff ℝ 1 A→
      Continuous ell→(∀i j,ContDiff ℝ 1 (fun x=>C x i j))→
      Differentiable ℝ form→ContDiff ℝ 2 φ→
      (∀x,normDot x (A x)=0)→
      (∀x,C x*C x=-(normActualPlanarSquareFactor C x) • (1:TransverseMatrix))→
      (∀x,normSameSectionTwist form x=D x • A x+
        normTransverseAct (C x) (normGrad f x-G x • A x)+f x • ell x)→
      (∀x a b,sectionExteriorAt form x a b=4*(star (fderiv ℝ φ x a)*fderiv ℝ φ x b).im)→
      (∀x:X,
        let R := normTransverseRadius Z x
        let p := R^(-1-δ/2:ℝ)*Real.sqrt (f x)
        let U := Real.sqrt (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x))
        let rem := normGrad D x-normTransverseAct (C x) (normGrad G x)
        let B := |D x|+(|(A x).1|/R+|(A x).2|/R)+
          (|(normGrad f x).1|+|(normGrad f x).2|)+|G x|+|f x|/R
        0<f x ∧ f x≤K*R^(-δ:ℝ) ∧ |G x|≤K*p ∧ ‖normGrad f x‖≤K*p ∧ f x/R≤K*p ∧
        |D x|≤K*R^(-1-δ:ℝ) ∧ |G x|≤K*R^(-1-δ:ℝ) ∧ ‖A x‖≤K*R^(-δ:ℝ) ∧
        ‖ell x‖≤K*R^(-1-δ:ℝ) ∧ ‖normSameSectionTwist form x‖≤K*R^(-1-δ:ℝ) ∧
        (∀i j:Fin 2,|C x i j|≤K ∧ |C x i j-normTransverseJ i j|≤K*R^(-δ:ℝ) ∧
          ∀k:Fin 2,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤K*R^(-1-δ:ℝ)) ∧
        (∀u∈({(1,0),(0,1)}:Set X),‖fderiv ℝ φ x u‖≤K*R^(-1-δ/2:ℝ)) ∧
        |killingTailPlanarCurl A x|≤K*(|D x|+|p|)+K*R^(-δ:ℝ)*(‖A x‖/R) ∧
        ‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤K*Z^(-δ/2:ℝ)*
          (p+‖A x‖/R+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖) ∧
        R*|rem.1|≤12*(K*K*R^(-δ:ℝ))*B+K*R^(-δ/2:ℝ)*|U| ∧
        R*|rem.2|≤12*(K*K*R^(-δ:ℝ))*B+K*R^(-δ/2:ℝ)*|U|)→
      Nonempty (NormTrueNullPlaneReceipt Z δ (40*K) L) := by
  obtain ⟨L₀,l₀,Dabs⟩ := norm_same_plane_D_final_budget_constant K k
  let B₀ := 2*K+1
  let L := 1+4*K+3*K+L₀+8*Real.pi+B₀^2
  have k0 : 0≤K := zero_le_one.trans k
  have b0 : 0≤B₀ := by unfold B₀;positivity
  have l0 : 0≤L₀ := zero_le_one.trans l₀
  have pπ : 0≤8*Real.pi := by positivity
  have l : 1≤L := by unfold L;linarith only [k0,l0,pπ,sq_nonneg B₀]
  refine ⟨L,l,?_⟩
  intro Z δ z1 d d₂ Asm Usm f D G A ell C form φ fC DC GC AC ellC CC formd φC gauge square twist Green rows
  let R := normTransverseRadius Z
  let p := normTrueNullPlaneP Z δ f
  let g := normGrad f
  let ε := Z^(-δ/2:ℝ)
  let A₀ := fun x=>‖A x‖/R x
  let U₀ := fun x=>Real.sqrt (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x))
  let M := fun x=>normGrad D x-normTransverseAct (C x) (normGrad G x)
  let HM := fun x=>R x*‖M x‖
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have r0 (x:X) : 0<R x := norm_transverse_physical_radius_pos Z z0 x
  have r1 (x:X) : 1≤R x := z1.trans
    ((le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1)
  have ε0 : 0≤ε := Real.rpow_nonneg z0.le _
  have grad_cont (q:X→ℝ) (Q:ContDiff ℝ 1 q) : Continuous (normGrad q) := by
    have qc := (Q.fderiv_right (m:=0) (by decide)).continuous
    exact (qc.clm_apply continuous_const).prodMk (qc.clm_apply continuous_const)
  have gr : Continuous g := grad_cont f (fC.of_le (by decide))
  have hrow (x:X) := rows x
  have fp (x:X) : 0<f x := (hrow x).1
  have fV (x:X) : f x≤K*R x^(-δ:ℝ) := (hrow x).2.1
  have fb (x:X) : f x≤K := (fV x).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (r1 x) (neg_nonpos.mpr d.le)) k0).trans_eq (mul_one _))
  have Gp (x:X) : |G x|≤K*p x := (hrow x).2.2.1
  have gp (x:X) : ‖g x‖≤K*p x := (hrow x).2.2.2.1
  have fP (x:X) : f x/R x≤K*p x := (hrow x).2.2.2.2.1
  have dp (x:X) : |D x|≤K*R x^(-1-δ:ℝ) := (hrow x).2.2.2.2.2.1
  have Gw (x:X) : |G x|≤K*R x^(-1-δ:ℝ) := (hrow x).2.2.2.2.2.2.1
  have Aw (x:X) : ‖A x‖≤K*R x^(-δ:ℝ) := (hrow x).2.2.2.2.2.2.2.1
  have ℓw (x:X) : ‖ell x‖≤K*R x^(-1-δ:ℝ) := (hrow x).2.2.2.2.2.2.2.2.1
  have formw (x:X) : ‖normSameSectionTwist form x‖≤K*R x^(-1-δ:ℝ) := (hrow x).2.2.2.2.2.2.2.2.2.1
  have Cw (x:X) := (hrow x).2.2.2.2.2.2.2.2.2.2.1
  have φw (x:X) := (hrow x).2.2.2.2.2.2.2.2.2.2.2.1
  have curl (x:X) := (hrow x).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hel (x:X) := (hrow x).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rem (x:X) := (hrow x).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨pI,pEq,pPos⟩,⟨GI,GBound⟩,⟨gradI,gradBound⟩,⟨fI,fBound⟩,DI,AI⟩ :=
    norm_true_physical_plane_positive_P_and_shadow_energies Z δ K z1 d k f G D g A
      fC.continuous GC.continuous DC.continuous gr AC.continuous fp fb
      (fun x=>(Gp x).trans_eq (by unfold p normTrueNullPlaneP;ring)) dp
      (fun x=>(gp x).trans_eq (by unfold p normTrueNullPlaneP;ring))
      (fun x=>(fP x).trans_eq (by unfold p normTrueNullPlaneP;ring)) Aw
  let nP := normPhysicalPlaneL2 p
  let nm := normPhysicalPlaneL2 D
  let nA := normPhysicalPlaneL2 A₀
  let nG := normPhysicalPlaneL2 G
  let nU := normPhysicalPlaneL2 U₀
  have APrice := (norm_actual_same_plane_A_price_absorbs_own_curl_error A D p Z δ K z0 d k
    AC gauge DI pI AI Asm curl).2
  have formaxis (x:X) (u:X) (hu:u∈({(1,0),(0,1)}:Set X)) : |form x u|≤K*R x^(-1-δ:ℝ) := by
    rcases (show u=(1,0)∨u=(0,1) from by simpa only [mem_insert_iff,mem_singleton_iff] using hu) with h|h
    · rw [h]
      exact (show |(normSameSectionTwist form x).1|≤‖normSameSectionTwist form x‖ by
        rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _).trans (formw x)
    · rw [h]
      exact (show |(normSameSectionTwist form x).2|≤‖normSameSectionTwist form x‖ by
        rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _).trans (formw x)
  have φC' := (φC.fderiv_right (m:=1) (by decide)).continuous
  have φ₀ : Continuous (normTransversePhi₁ φ) := φC'.clm_apply continuous_const
  have φ₁ : Continuous (normTransversePhi₂ φ) := φC'.clm_apply continuous_const
  obtain ⟨iφ₀,iφ₁,_⟩ := norm_transverse_actual_three_Maxwell_integrals Z δ K K z1 d k0 k0 φ φ₀ φ₁
    (fun x=>φw x (1,0) (by simp)) (fun x=>φw x (0,1) (by simp))
  obtain ⟨_,UI,Ueq,_⟩ := norm_same_plane_exact_Maxwell_pair_L2 φ Z δ K z1 d k0 φC
    (fun x=>φw x (1,0) (by simp)) (fun x=>φw x (0,1) (by simp))
  have ub := (norm_same_graph_Maxwell_U_with_integrability_and_boundary Z δ K K z1 d k0 k0 Usm
    φ form f A φC formd fC.continuous AC.continuous fp fb Green Aw formaxis φw hel).2.2
  have UPrice : nU≤(3*K)*ε*(nA+nP) := by
    change normPhysicalPlaneL2 U₀≤(3*K)*ε*(nA+nP)
    rw [Ueq]
    change Real.sqrt ((∫x,Complex.normSq (normTransversePhi₁ φ x))+
      (∫x,Complex.normSq (normTransversePhi₂ φ x)))≤3*K*ε*(nP+nA) at ub
    exact ub.trans_eq (by ring)
  have CG (i j:Fin 2) : Continuous (fun x=>C x i j) := (CC i j).continuous
  have gradG := grad_cont G GC
  have ActG : Continuous (fun x=>normTransverseAct (C x) (normGrad G x)) :=
    (((CG 0 0).mul gradG.fst).add ((CG 0 1).mul gradG.snd)).prodMk
      (((CG 1 0).mul gradG.fst).add ((CG 1 1).mul gradG.snd))
  have MC : Continuous M := (grad_cont D DC).sub ActG
  obtain ⟨HI,RPrice⟩ := norm_actual_mixed_remainder_entire_plane_price Z δ K z0 d k M A g D G f U₀ MC
    UI DI AI gradI GI fI rem
  have cv (x:X) (i j k:Fin 2) : |fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤K/R x := by
    refine ((Cw x i j).2.2 k).trans ?_
    have q := Real.rpow_le_rpow_of_exponent_le (r1 x) (show (-1-δ:ℝ)≤ -1 by linarith only [d])
    rw [div_eq_mul_inv,←Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left q k0
  have mix (x:X) : normGrad D x=normTransverseAct (C x) (normGrad G x)+M x := by unfold M; abel
  have db := norm_actual_multiplier_D_energy_from_rows D G C M Z δ K z1 d k DC GC CC
    square mix dp Gw (fun x i j=>(Cw x i j).1) cv HI MC
  have RS : normPhysicalPlaneL2 HM≤Real.sqrt 6*(K*ε*nU+12*K^2*ε^2*(nm+2*nA+4*K*nP)) := by
    refine RPrice.trans ?_
    have a₁ : normPhysicalPlaneL2 (fun x=>‖g x‖)≤K*nP := gradBound
    have a₂ : nG≤K*nP := GBound
    have a₃ : normPhysicalPlaneL2 (fun x=>f x/R x)≤K*nP := fBound
    have P₁ : nm+2*nA+2*normPhysicalPlaneL2 (fun x=>‖g x‖)+nG+
        normPhysicalPlaneL2 (fun x=>f x/R x)≤nm+2*nA+4*K*nP := by
      linarith only [a₁,a₂,a₃]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left P₁ (by positivity))) (Real.sqrt_nonneg _)
  have MB := Dabs ε nm nA nU nG nP (normPhysicalPlaneL2 HM) ε0
    (norm_physical_plane_l2_nonneg _) (norm_physical_plane_l2_nonneg _) (norm_physical_plane_l2_nonneg _)
    (norm_physical_plane_l2_nonneg _) db GBound RS
  obtain ⟨dy,yd,yI,yP,Sbound⟩ := norm_actual_same_plane_final_Stokes_physical_fields
    f D G A ell C form φ Z δ K z1 d d₂ k (fC.differentiable (by decide)) AC.continuous DC.continuous GC.continuous ellC
    CC formd φC fp fV (fun x i j=>(Cw x i j).1) (fun x i j=>(Cw x i j).2.1)
    (fun x i j k=>(Cw x i j).2.2 k) ℓw formw DI GI AI iφ₀ iφ₁ Green twist
  let Y := normActualStokesTranspose C (normActualRadialVector Z δ)
  have U_sq : nU^2=(∫x,Complex.normSq (normTransversePhi₁ φ x))+(∫x,Complex.normSq (normTransversePhi₂ φ x)) := by
    have p₀ : 0≤∫x,Complex.normSq (normTransversePhi₁ φ x) := integral_nonneg (fun _=>Complex.normSq_nonneg _)
    have p₁ : 0≤∫x,Complex.normSq (normTransversePhi₂ φ x) := integral_nonneg (fun _=>Complex.normSq_nonneg _)
    rw [show nU=normPhysicalPlaneL2 U₀ from rfl,Ueq,Real.sq_sqrt (add_nonneg p₀ p₁)]
  have pExact : nP^2=∫x,f x*normTransverseWeight Z δ x := pEq
  have Sc : |∫x,f x*normDiv Y x|≤L*(nU^2+2*nA^2+nm^2+nG^2+2*nP^2) := by
    have localS : |∫x,f x*normDiv Y x|≤8*Real.pi*nU^2+
        B₀^2*(2*nA^2+nm^2+nG^2+2*nP^2) := by
      rw [U_sq,norm_physical_plane_l2_sq A₀,norm_physical_plane_l2_sq D,norm_physical_plane_l2_sq G,pExact]
      exact Sbound
    have Q : 0≤2*nA^2+nm^2+nG^2+2*nP^2 := by positivity
    have Lπ : 8*Real.pi≤L := by unfold L;linarith only [k0,l0,sq_nonneg B₀]
    have LB : B₀^2≤L := by unfold L;linarith only [k0,l0,pπ]
    calc
      _≤8*Real.pi*nU^2+B₀^2*(2*nA^2+nm^2+nG^2+2*nP^2) := localS
      _≤L*nU^2+L*(2*nA^2+nm^2+nG^2+2*nP^2) :=
        add_le_add (mul_le_mul_of_nonneg_right Lπ (sq_nonneg nU)) (mul_le_mul_of_nonneg_right LB Q)
      _=_ := by ring
  refine ⟨⟨f,normDiv Y,nm,nA,nU,nG,fC.continuous,dy,fp,yI,yd,
    norm_physical_plane_l2_nonneg _,norm_physical_plane_l2_nonneg _,norm_physical_plane_l2_nonneg _,
    norm_physical_plane_l2_nonneg _,pEq,?_,?_,?_,?_,Sc⟩⟩
  · exact APrice.trans (mul_le_mul_of_nonneg_right (by unfold L;linarith only [k0,l0,pπ,sq_nonneg B₀])
      (add_nonneg (norm_physical_plane_l2_nonneg _) (norm_physical_plane_l2_nonneg _)))
  · exact UPrice.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold L;linarith only [k0,l0,pπ,sq_nonneg B₀]) ε0)
      (add_nonneg (norm_physical_plane_l2_nonneg _) (norm_physical_plane_l2_nonneg _)))
  · have m0 : 0≤nm := norm_physical_plane_l2_nonneg _
    have a0 : 0≤nA := norm_physical_plane_l2_nonneg _
    have U0 : 0≤nU := norm_physical_plane_l2_nonneg _
    have P0 : 0≤nP := norm_physical_plane_l2_nonneg _
    have b : 0≤nP+ε*nU+ε^2*(nm+nA+nP) :=
      add_nonneg (add_nonneg P0 (mul_nonneg ε0 U0))
        (mul_nonneg (sq_nonneg ε) (add_nonneg (add_nonneg m0 a0) P0))
    exact MB.trans (mul_le_mul_of_nonneg_right (by unfold L;linarith only [k0,pπ,sq_nonneg B₀]) b)
  · exact GBound.trans (mul_le_mul_of_nonneg_right (by unfold L;linarith only [k0,l0,pπ,sq_nonneg B₀])
      (norm_physical_plane_l2_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_true_plane_measured_rows_produce_Stokes_receipt

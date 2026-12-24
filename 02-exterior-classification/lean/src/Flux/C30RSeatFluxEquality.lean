import integration_tod3.PairedFluxActualPhysicalBulkPrices
import integration_tod3.SpinActualGrowingCorePairedRigidity
import integration_tod3.RecoveryActualEqualityScalarFromSameDefects

/-! Equality in the pointwise comparison (C30R, TeX 4774–4815).
The first branch includes ties. On that branch a nonzero second electric
field may remain and the two amplitudes have *opposite* transports.
On the common-field branch the entire second electric field vanishes.
No spinor and no assumption of saturation of an individual square. -/
namespace EMClassification.Tod3.C30RSeatFlux

open PairedGeometry SwitchedFlux SpinEnd Recovery
noncomputable section
set_option autoImplicit false

private theorem defect_nonneg (s : ActualPairSlot) : 0 ≤ defectQuadratic s := by
  exact add_nonneg (add_nonneg (add_nonneg s.K_nonneg (norm_sq3_nonneg _))
    (norm_sq3_nonneg _)) (norm_sq3_nonneg _)

private theorem grad_zero_iff (a : ℝ) (da F : V3) :
    scalarGradError a da F = 0 ↔ (2:ℝ) • da = a • F := by
  rw [scalarGradError, norm_sq3_zero, sub_eq_zero]

private theorem cross_zero (x : V3) : cross3 x 0 = 0 := by
  funext i
  fin_cases i <;> simp [cross3]

private theorem H_zero_of_fields (s : ActualPairSlot) (z : ℝ)
    (hK : s.K₂ = 0) (he : s.E₁ = 0) (hb : s.B₁ = 0) (hc : s.c = 0) : s.H z = 0 := by
  have hmag : s.magnetic = 0 := by rw [s.B_exact, hc, he, hb]; simp [qRaw]
  simp [ActualPairSlot.H,physicalH,hK,he,hb,hc,hmag,qRaw,sq3,dot3]

/-- A necessary and sufficient equality criterion for a positive pair on the
original real slots, both at a face lapse and in the interior. -/
theorem equality_iff_of_original_frame
    (s : ActualPairSlot) (K : M3) (X E dp dn dt dv dw : V3) (b v w : ℝ)
    (symm : ∀ i j,K i j=K j i) (trace0 : K 0 0+K 1 1+K 2 2=0)
    (K_eq : matrixSq K=s.K₂) (W_eq : sq3 X+b^2=s.W₀)
    (hp : dp=s.n • E-cross3 X s.magnetic)
    (hn : dn=s.p • E-matrixAt K X-b • s.magnetic-pRaw s.a s.j s.E₁ s.B₁-
        (s.n/2) • cross3 X s.c)
    (D : dt=(4/5*s.δ) • (dn-s.σ • dp)) (P : 0<v^2+w^2) :
    Ractual s E X dt b v w dv dw = 0 ↔
      K=0 ∧ s.E₁=0 ∧ s.B₁=0 ∧ s.c=0 ∧
      (if s.t*(v^2+w^2) ≤ v^2-w^2 then
          (2:ℝ) • dv=v • E ∧ (2:ℝ) • dw=w • (-E)
       else E=0 ∧ dv=0 ∧ dw=0) := by
  have gradN (a:ℝ) (da F:V3) : 0≤scalarGradError a da F := norm_sq3_nonneg _
  have prices := actual_paired_physical_pointwise_prices s K X E dp dn dt dv dw b v w
    symm trace0 K_eq W_eq hp hn D P
  dsimp only at prices
  have GG := actual_sourceG_controls s K X E dp dn b symm trace0 K_eq W_eq hp hn
  dsimp only at GG
  rw [←D] at GG
  constructor
  · intro eqr
    have paid := prices.2.2
    rw [eqr,mul_zero] at paid
    have cost : defectQuadratic s=0 := by
      by_contra z
      exact (not_lt_of_ge paid) (mul_pos P (lt_of_le_of_ne (defect_nonneg s) (Ne.symm z)))
    obtain ⟨k,e,m,c,_⟩ := actual_same_paired_defect_zero_erases_original_fields s cost
    have k0 := (actual_same_shape_square_zero_iff K).mp (K_eq.trans k)
    refine ⟨k0,e,m,c,?_⟩
    have star : EStar s E b=E := by simp [EStar,c]
    have plus : EPlus s E X b=E := by simp [EPlus,star,c,cross_zero]
    have minus : negEMinus s E X b= -E := by simp [negEMinus,star,c,cross_zero]
    have y : commonY s E X b=s.t • E := by simp [commonY,star,c,cross_zero]
    by_cases split : s.t*(v^2+w^2) ≤ v^2-w^2
    · rw [ite_eq_left split]
      have sum : scalarGradError v dv E+scalarGradError w dw (-E)=0 := by
        simpa [Ractual,split,plus,minus,H_zero_of_fields s _ k e m c] using eqr
      exact ⟨(grad_zero_iff ..).1 (by linarith only [sum,gradN v dv E,gradN w dw (-E)]),
        (grad_zero_iff ..).1 (by linarith only [sum,gradN v dv E,gradN w dw (-E)])⟩
    · rw [ite_eq_right split]
      let Y := commonY s E X b
      let L := sourceG s (EStar s E b) dt
      have lower : 0≤L := by linarith only [GG.1,norm_sq3_nonneg (EStar s E b)]
      have sum : scalarGradError v dv Y+scalarGradError w dw Y + (v^2+w^2)*L=0 := by
        simpa only [Ractual,ite_eq_right split] using eqr
      have lterm := mul_nonneg P.le lower
      have noL : L=0 := by
        by_contra nz
        have z := mul_pos P (lt_of_le_of_ne lower (Ne.symm nz))
        linarith only [sum,gradN v dv Y,gradN w dw Y,z]
      have hE : E=0 := by
        apply (norm_sq3_zero E).mp
        have e75 : sq3 (EStar s E b)≤75*L := GG.1
        rw [star,noL,mul_zero] at e75
        exact le_antisymm e75 (norm_sq3_nonneg _)
      have y0 : Y=0 := by dsimp [Y]; rw [y,hE,smul_zero]
      have one (a : ℝ) (u : V3) (hu : scalarGradError a u Y=0) : u=0 := by
        have hf := (grad_zero_iff a u Y).mp hu
        rw [y0,smul_zero] at hf
        exact (smul_eq_zero.mp hf).resolve_left (by norm_num)
      exact ⟨hE,one v dv (by linarith only [sum,gradN v dv Y,gradN w dw Y,lterm]),
        one w dw (by linarith only [sum,gradN v dv Y,gradN w dw Y,lterm])⟩
  · rintro ⟨hk,he,hb,hc,transport⟩
    have k : s.K₂=0 := K_eq.symm.trans ((actual_same_shape_square_zero_iff _).mpr hk)
    have star : EStar s E b=E := by simp [EStar,hc]
    have plus : EPlus s E X b=E := by simp [EPlus,star,hc,cross_zero]
    have minus : negEMinus s E X b= -E := by simp [negEMinus,star,hc,cross_zero]
    by_cases split : s.t*(v^2+w^2) ≤ v^2-w^2
    · rw [ite_eq_left split] at transport
      have u := (grad_zero_iff ..).2 transport.1
      have r := (grad_zero_iff ..).2 transport.2
      simp [Ractual,split,plus,minus,u,r,H_zero_of_fields s _ k he hb hc]
    · rw [ite_eq_right split] at transport
      have hE := transport.1
      simp [Ractual,split,commonY,EStar,hE,hc,cross_zero,transport.2.1,transport.2.2,
        scalarGradError,sourceG,H_zero_of_fields s _ k he hb hc,sq3,dot3]

/-- No positivity fiction at a joint zero: the residual here only sees the
two differentials. In particular pointwise rigidity cannot be read here. -/
theorem at_joint_zero (s : ActualPairSlot) (X E dt dv dw : V3) (b : ℝ) :
    Ractual s E X dt b 0 0 dv dw = 4*(sq3 dv+sq3 dw) := by
  simp [Ractual,scalarGradError,sq3_smul]
  ring

#print axioms equality_iff_of_original_frame
#print axioms at_joint_zero

end
end EMClassification.Tod3.C30RSeatFlux

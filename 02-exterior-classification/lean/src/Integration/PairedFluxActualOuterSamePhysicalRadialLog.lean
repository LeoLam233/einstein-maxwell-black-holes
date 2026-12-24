import integration_tod3.PairedFluxActualOuterPhysicalLapseShiftRate
import integration_tod3.SpinActualOriginalWeakOuterBothLimits

/-! Assemble the distinguished signed radial rate on the same
native h and Maxwell rows, from true Ernst logs and nothing
stronger than the already established lapse comparison. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 RestHarmonic RestNewton SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 21000000

theorem actual_outer_signed_radial_log_from_same_registered_comparison
    (g : SpatialCov2) (x : SpaceModel) (E Φ : SpaceModel→ℂ) (β : ℂ)
    (S : ActualPairSlot) (E₂ X : V3) (Λ A : ℝ)
    (A₁ : 1≤A) (r₁ : 1≤‖x‖)
    (hf : IsUnit (g x).det) (sy : ∀ i j,g x i j=g x j i)
    (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic (g x) v)
    (hBound : ∀ i j,|(‖x‖^2 • g x) i j|≤2)
    (hInv : ∀ i j,|((‖x‖^2 • g x)⁻¹) i j|≤2)
    (half : 40*A^2*(1+Real.log ‖x‖)/‖x‖≤1/4)
    (price : ActualOuterErnstFourRealPrices E Φ β A x)
    (phys :
      let P := fun y=>(actualWeakErnstP E y).re
      let b := fun y=> -(actualWeakErnstP E y).im
      let a := fun y=>(actualWeakErnstC E Φ y).re
      let j := fun y=>(actualWeakErnstC E Φ y).im
      S.p=P x ∧ S.a=a x ∧ S.j=j x ∧
      ‖x‖/2≤Λ ∧ ‖x‖/2≤S.p ∧ Λ≤S.n ∧
      Λ^2=S.p^2+(b x)^2+S.a^2+S.j^2-1 ∧ sq3 X-S.n^2= -(Λ^2) ∧
      actualNativeFrameD g P x=S.n • E₂-cross3 X S.magnetic ∧
      actualNativeFrameD g b x=(-S.n) • S.magnetic-cross3 X E₂ ∧
      actualNativeFrameD g a x=S.n • S.E₁-cross3 X S.B₁ ∧
      actualNativeFrameD g j x=(-S.n) • S.B₁-cross3 X S.E₁) :
    let F := EPlus S E₂ X (-(actualWeakErnstP E x).im)
    let W := (actualSpinCoframe (g x)).mulVec x.ofLp
    let K := 96*(18*A)*5*(40*A^2)+6*A+2*(4*A^2+A+1)
    |dot3 F W-1|≤K*(1+Real.log ‖x‖)/‖x‖ := by
  intro F W K
  let r := ‖x‖
  let l := 1+Real.log r
  let θ : SpaceModel := r⁻¹ • x
  let P := fun y=>(actualWeakErnstP E y).re
  let b := fun y=> -(actualWeakErnstP E y).im
  let a := fun y=>(actualWeakErnstC E Φ y).re
  let j := fun y=>(actualWeakErnstC E Φ y).im
  let H := 18*A
  let D := 4*A^2+A+1
  let T := 40*A^2
  let η := Real.sqrt (T*l/r)
  have r0 : 0<r := zero_lt_one.trans_le r₁
  have l1 : 1≤l := by unfold l; linarith only [Real.log_nonneg r₁]
  have l0 : 0≤l := zero_le_one.trans l1
  have lr : l≤r := by unfold l; linarith only [Real.log_le_sub_one_of_pos r0]
  have A0 : 0≤A := zero_le_one.trans A₁
  have A2 : A≤A^2 := by nlinarith only [mul_nonneg A0 (sub_nonneg.mpr A₁)]
  have m : η^2=T*l/r := Real.sq_sqrt (by unfold T; positivity)
  have η0 : 0≤η := Real.sqrt_nonneg _
  have η1 : η≤1/2 := by
    unfold η
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by simpa only [T,l,r,show ((1:ℝ)/2)^2=1/4 by norm_num] using half⟩
  have η21 : η^2≤η := by
    nlinarith only [mul_nonneg η0 (show 0≤1-η by linarith only [η1])]
  obtain ⟨p0,a0,j0,L0,P0,LN,Lsq,Xsq,rP,rb,ra,rj⟩ := phys
  obtain ⟨Pv,bv,av,jv,dr⟩ := price
  change S.p=P x at p0
  change S.a=a x at a0
  change S.j=j x at j0
  have pval : |S.p-r|≤A*l := by simpa only [p0] using Pv
  have aval : |S.a|≤A := by simpa only [a0] using av
  have jval : |S.j|≤A := by simpa only [j0] using jv
  have L := actual_outer_same_lapse_and_shift_from_true_scalar_comparison S X r l A Λ (b x)
    r0 l1 lr A₁ L0 P0 LN Lsq pval bv aval jval Xsq
  have rN : r/2≤S.n := L0.trans LN
  have unitθ : ‖θ‖=1 := by
    unfold θ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r0),inv_mul_cancel₀ r0.ne']
  have θB (i : Ix3) : |θ i|≤1 := by
    simpa only [Real.norm_eq_abs,unitθ] using PiLp.norm_apply_le θ i
  have θS : sq3 θ.ofLp=1 := by
    have Z := EuclideanSpace.norm_sq_eq θ
    rw [unitθ,one_pow] at Z
    simpa only [sq3,dot3,Fin.sum_univ_three,Real.norm_eq_abs,←pow_two,sq_abs] using Z.symm
  have xr : r • θ=x := by unfold θ; rw [smul_smul,mul_inv_cancel₀ r0.ne',one_smul]
  have pθ (i : Ix3) : |graphDir (endUnitAxis i) P x-θ i|≤A*l/r := by
    have w : θ i=x i/r := by unfold θ; change r⁻¹*x i=x i/r; rw [div_eq_mul_inv,mul_comm]
    rw [w]
    exact (dr i).1
  have pB (i : Ix3) : |graphDir (endUnitAxis i) P x|≤2*A := by
    have v := abs_add_le (graphDir (endUnitAxis i) P x-θ i) (θ i)
    rw [sub_add_cancel] at v
    have Z : A*l/r≤A := (div_le_iff₀ r0).mpr (mul_le_mul_of_nonneg_left lr A0)
    linarith only [v,pθ i,θB i,Z,A₁]
  have bor (f : SpaceModel→ℝ) (D : ℝ) (D₀ : 0≤D)
      (q : ∀ i,|graphDir (endUnitAxis i) f x|≤D) :
      sq3 (S.n⁻¹ • actualNativeFrameD g f x)≤(9*D)^2 :=
    actual_outer_same_frame_native_derivative_price g f x r S.n D r0 rN D₀ hf sy po hInv q
  have D1 : 9*(A*l/r)≤η^2 := by
    rw [m]
    unfold T
    calc
      9*(A*l/r)=(9*A*l)/r := by ring
      _≤40*A^2*l/r := by
        apply div_le_div_of_nonneg_right _ r0.le
        nlinarith only [mul_le_mul_of_nonneg_right A2 l0,mul_nonneg A0 l0]
  have D2 : A*l/r^2≤A*l/r := by
    exact div_le_div_of_nonneg_left (mul_nonneg A0 l0) r0
      (by nlinarith only [mul_nonneg r0.le (sub_nonneg.mpr r₁)])
  have qA : sq3 (S.n⁻¹ • actualNativeFrameD g a x)≤η^4 := by
    refine (bor a (A*l/r) (by positivity) (fun i=>((dr i).2.2.1).trans D2)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) D1 2).trans_eq (by ring)
  have qJ : sq3 (S.n⁻¹ • actualNativeFrameD g j x)≤η^4 := by
    refine (bor j (A*l/r) (by positivity) (fun i=>((dr i).2.2.2).trans D2)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) D1 2).trans_eq (by ring)
  have qB : sq3 (S.n⁻¹ • actualNativeFrameD g b x)≤η^2 := by
    refine (bor b (A*l/r) (by positivity) (fun i=>(dr i).2.1)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (D1.trans η21) 2
  have qX : sq3 (S.n⁻¹ • X)≤η^2 := by
    rw [m]
    refine L.2.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ l0) r0.le)
    unfold T
    nlinarith only [sq_nonneg (A-1),A₁]
  have qm : |b x/S.m|≤η := by
    refine (L.2.2.trans ?_).trans η21
    exact (show 2*A*l/r≤9*(A*l/r) by
      have e : 0≤A*l/r := by positivity
      calc
        2*A*l/r=2*(A*l/r) := by ring
        _≤9*(A*l/r) := by linarith only [e]).trans D1
  have qW : sq3 ((actualSpinCoframe (g x)).mulVec (r • θ.ofLp))≤5^2 := by
    rw [actual_spin_physical_frame_norm_same_metric _ _ sy po]
    have G : spinPhysicalQuadratic (g x) (r • θ.ofLp)=
        spinPhysicalQuadratic (r^2 • g x) θ.ofLp := by
      unfold spinPhysicalQuadratic
      simp only [Fin.sum_univ_three,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [G]
    exact ((le_abs_self _).trans (actual_spin_outer_bounded_cartesian_physical_quadratic _ _ 2 1
      (by norm_num) (by norm_num) hBound θB)).trans (by norm_num)
  have qP : sq3 (S.n⁻¹ • actualNativeFrameD g P x)≤H^2 :=
    (bor P (2*A) (by positivity) pB).trans_eq (by unfold H; ring)
  have J := actual_outer_signed_E_radial_log_price_with_weak_shift g x θ P S E₂ X
    (actualNativeFrameD g b x) (actualNativeFrameD g a x) (actualNativeFrameD g j x)
    (b x) r l A D H 5 T η sy po r0 l0 A0 (by unfold D; positivity)
    (by unfold H; linarith only [A₁]) (by norm_num) η0 η1 rN L.1 θB θS pθ qW
    ⟨rP,rb,ra,rj⟩ qX qP qB qA qJ
    (aval.trans (by unfold H; linarith only [A0])) (jval.trans (by unfold H; linarith only [A0])) qm m.le
  have rr : r • θ.ofLp=x.ofLp := congrArg WithLp.ofLp xr
  rw [rr] at J
  exact J

#print axioms actual_outer_signed_radial_log_from_same_registered_comparison
end
end EMClassification.Tod3.SpinEnd

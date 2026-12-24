import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SIGMA_TRUE_FIRST_JET_PRICE_R6
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SIGMA_CORRECTIONS_SAME_ERST_JETS_R4

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Use the actual normalized Ernst real/twist slots and the
same two complex-ratio rows to pay the scale, lapse-cap gap,
and σ derivative before the graph is bootstrapped. -/
theorem actualOuter_original_scale_and_sigma_prices_from_same_Ernst_first_rows
    (Λ p b c d : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) (r W A : ℝ)
    (r1 : 1≤r) (W1 : 1≤W) (Wr : W^2≤r) (A1 : 1≤A)
    (ΛD : DifferentiableAt ℝ Λ x) (pD : DifferentiableAt ℝ p x)
    (bD : DifferentiableAt ℝ b x) (cD : DifferentiableAt ℝ c x)
    (dD : DifferentiableAt ℝ d x)
    (Lr : r/2≤Λ x) (pr : r/2≤p x)
    (bB : |b x|≤A*W) (cB : |c x|≤A) (dB : |d x|≤A)
    (p1 : |normCutSpatialPartial p x i|≤A)
    (b1 : |normCutSpatialPartial b x i|≤A*W/r)
    (c1 : |normCutSpatialPartial c x i|≤A*W/r^2)
    (d1 : |normCutSpatialPartial d x i|≤A*W/r^2) :
    let B := fun y=>b y^2+c y^2+d y^2-1
    let J := fun y=>1-(c y^2+d y^2)/2
    let m := fun y=>p y+J y
    let σ := fun y=>Λ y/(2*m y)
    r/2≤m x → m x≤2*r →
    (fun y=>Λ y^2)=ᶠ[𝓝 x](fun y=>p y^2+B y) →
    |m x-Λ x|≤12*A^2 ∧ (1/8:ℝ)≤σ x ∧
    |normCutSpatialPartial σ x i|≤(10*(6*A^2)^2+2*(6*A^2))*W^2/r^2 := by
  intro B J m σ mr mr' square
  let D : (SpaceModel→ℝ)→ℝ := fun f=>normCutSpatialPartial f x i
  have r0 : 0<r := zero_lt_one.trans_le r1
  have L0 : 0<Λ x := (half_pos r0).trans_le Lr
  have p0 : 0≤p x := (half_pos r0).le.trans pr
  have m0 : 0<m x := (half_pos r0).trans_le mr
  have A0 : 0≤A := zero_le_one.trans A1
  have W0 : 0≤W := zero_le_one.trans W1
  have WW : W≤W^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr W1) W0]
  have WW1 : 1≤W^2 := W1.trans WW
  have AA : A≤A^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr A1) A0]
  obtain ⟨BD,JD,Bread,Jread⟩ := actualOuter_native_sigma_corrections_read_same_Ernst_jets
    b c d x i bD cD dD
  obtain ⟨Bv,Jv,Bj,Jj⟩ := actualOuter_native_sigma_corrections_have_true_log_first_jet_price
    r W A (b x) (c x) (d x) (D b) (D c) (D d) r1 W1 A1 bB cB dB b1 c1 d1
  have A46 : 4*A^2≤6*A^2 := by nlinarith only [sq_nonneg A]
  have A26 : 2*A^2≤6*A^2 := by nlinarith only [sq_nonneg A]
  have Bb : |B x|≤(6*A^2)*W^2 :=
    Bv.trans (mul_le_mul_of_nonneg_right A46 (sq_nonneg _))
  have Jb : |J x|≤6*A^2 := Jv.trans (by nlinarith only [sq_nonneg A])
  have Bp : |D B|≤(6*A^2)*W^2/r := by
    have R : D B=2*(b x*D b+c x*D c+d x*D d) := Bread
    rw [R]
    exact Bj
  have Jp : |D J|≤(6*A^2)*W^2/r^2 := by
    have R : D J=-(c x*D c+d x*D d) := Jread
    rw [R]
    exact Jj.trans (div_le_div_of_nonneg_right
      (mul_le_mul A26 WW W0 (by positivity)) (sq_nonneg _))
  obtain ⟨val,JΛ,Jσ⟩ := actualOuter_native_sigma_first_read_cancels_same_P2_jet
    Λ p B J x i L0 p0 m0 ΛD pD BD JD square
  have dm : D m=D p+D J := by
    have h : HasFDerivAt m (fderiv ℝ p x+fderiv ℝ J x) x := pD.hasFDerivAt.add JD.hasFDerivAt
    change fderiv ℝ m x (endUnitAxis i)=_
    rw [h.fderiv,_root_.add_apply]
    rfl
  change D σ=(m x*(D Λ-D m)+(m x-Λ x)*D m)/(2*(m x)^2) at Jσ
  rw [dm] at Jσ
  obtain ⟨_,G,_,S⟩ := actualOuter_native_sigma_first_scalar_price
    r (W^2) (6*A^2) (Λ x) (p x) (B x) (J x) (D Λ) (D p) (D B) (D J) (D σ)
    r1 WW1 Wr (by positivity) Lr pr mr Bb Jb (p1.trans (by linarith only [AA,sq_nonneg A]))
    Bp Jp val JΛ Jσ
  refine ⟨G.trans_eq (by ring),?_,S⟩
  change (1/8:ℝ)≤Λ x/(2*m x)
  apply (le_div_iff₀ (show 0<2*m x by positivity)).mpr
  linarith only [Lr,mr']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_scale_and_sigma_prices_from_same_Ernst_first_rows
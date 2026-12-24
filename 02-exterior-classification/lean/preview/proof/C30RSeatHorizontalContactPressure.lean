import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import TOD4_HORIZONTAL_SHARP_ACTUAL_MAXIMAL_FLUX_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section

/-- The lapse entering the contact continuation is measured by the
raised graph normal of this very metric. No independently assigned
`Nsharp` or lower bound on it occurs in this identity. -/
theorem c30rSharpMeasuredLapse (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (gs : (G x).transpose=G x) (gu : IsUnit (G x).det) :
    -chartB G x (stationaryGraphNormalCoord G p x) (eAxis 0)=
      (Real.sqrt (stationaryGraphPressure G p x))⁻¹ := by
  let P := stationaryGraphPressure G p x
  let n := fun i : Ix4=>stationaryGraphNormalCoord G p x i
  let c := actualFillingTimeGraphConormal (p x)
  have ex : n=(-(Real.sqrt P)⁻¹) • ((G x)⁻¹ *ᵥ c) := by
    funext i
    have r := actualFilling_true_normal_same_full_conormal_raised G p x i
    change n i= -(((G x)⁻¹ *ᵥ c) i)/Real.sqrt P at r
    rw [r]
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have low : G x *ᵥ n=(-(Real.sqrt P)⁻¹) • c := by
    rw [ex,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ gu,Matrix.one_mulVec]
  have mr (i : Ix4) : G x i 0=G x 0 i := congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m 0 i) gs
  have h : chartB G x (stationaryGraphNormalCoord G p x) (eAxis 0)=(G x *ᵥ n) 0 := by
    rw [chartB_eval]
    change (∑ i,∑ j,G x i j*(n i*(if j=0 then 1 else 0)))=_
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mr,Matrix.mulVec,dotProduct]
  rw [h,low]
  change -((-(Real.sqrt P)⁻¹)*1)=(Real.sqrt P)⁻¹
  ring

/-- Equal to a/L^(2/3) times the actual normal lapse 1/sqrt(P).
This form exposes the power of L that is harmless in the limit. -/
def c30rScaledPhysicalLapse (s L P : ℝ) : ℝ := Real.sqrt (1-s^2)*L^(1/3:ℝ)/(L*Real.sqrt P)
def c30rLocalMassRead (s L : ℝ) : ℝ := (1+s)^2/(2*L)

theorem c30rScaledPhysicalLapse_is_pairing (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (gs : (G x).transpose=G x) (gu : IsUnit (G x).det) (s L : ℝ) (hL : 0<L) :
    c30rScaledPhysicalLapse s L (stationaryGraphPressure G p x)=
      Real.sqrt (1-s^2)*L^(-(2/3):ℝ)*(-chartB G x (stationaryGraphNormalCoord G p x) (eAxis 0)) := by
  rw [c30rSharpMeasuredLapse G p x gs gu]
  have e : L^(-(2/3):ℝ)=L^(1/3:ℝ)/L := by
    rw [show -(2/3:ℝ)=(1/3:ℝ)-1 by ring,Real.rpow_sub hL,Real.rpow_one]
  rw [e]
  simp only [c30rScaledPhysicalLapse,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem c30rContactIffRealConePrice (s L P : ℝ) (s0 : 0≤s) (s1 : s≤1) (lp : 0<L) (pp : 0<P) :
    c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L ↔
      4*(1-s^2)*(L^(1/3:ℝ))^2≤(1+s)^4*P := by
  let a := Real.sqrt (1-s^2)
  let b := L^(1/3:ℝ)
  let d := (1+s)^2
  let k := Real.sqrt P
  have kp : 0<k := Real.sqrt_pos.mpr pp
  have b0 : 0<b := Real.rpow_pos_of_pos lp _
  have a0 : 0≤a := Real.sqrt_nonneg _
  have ar : a^2=1-s^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr s1) (show 0≤1+s by linarith)])
  have kr : k^2=P := Real.sq_sqrt pp.le
  have d0 : 0≤d := sq_nonneg _
  have fr : c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L ↔ (2*a*b)*L≤(d*k)*L := by
    change a*b/(L*k)≤d/(2*L) ↔ _
    rw [div_le_div_iff₀ (mul_pos lp kp) (mul_pos (by norm_num) lp)]
    constructor <;> intro t <;> linarith only [t]
  rw [fr,mul_le_mul_iff_left₀ lp,←sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) a0) b0.le) (mul_nonneg d0 kp.le)]
  have leq : (2*a*b)^2=4*(1-s^2)*b^2 := by rw [←ar]; ring
  have req : (d*k)^2=(1+s)^4*P := by rw [mul_pow,kr]; unfold d; ring
  rw [leq,req]

/-- Positive prelimit physical graphs, C1 pressure convergence, and the
true contact bound force a strictly positive pressure for the limiting
zero-parameter graph. No lower-*lapse* or lower-*pressure* hypothesis
at the limit, and no separate limiting radiative field, is needed. -/
theorem c30rClosedContactPaysLimitingCone
    (s L P : ℕ→ℝ) (L₀ P₀ : ℝ)
    (sL : Tendsto s atTop (𝓝 0)) (LL : Tendsto L atTop (𝓝 L₀)) (PL : Tendsto P atTop (𝓝 P₀)) (lp : 0<L₀)
    (pre : ∀ᶠ j in atTop,0≤s j ∧ s j≤1 ∧ 0<L j ∧ 0<P j ∧ c30rScaledPhysicalLapse (s j) (L j) (P j)≤c30rLocalMassRead (s j) (L j)) :
    4*(L₀^(1/3:ℝ))^2≤P₀ ∧ 0<P₀ ∧
    0<c30rScaledPhysicalLapse 0 L₀ P₀ ∧ c30rScaledPhysicalLapse 0 L₀ P₀≤c30rLocalMassRead 0 L₀ ∧
    Tendsto (fun j=>c30rScaledPhysicalLapse (s j) (L j) (P j)) atTop (𝓝 (c30rScaledPhysicalLapse 0 L₀ P₀)) := by
  have bL := LL.rpow_const (show L₀≠0 ∨ 0≤(1/3:ℝ) from Or.inl lp.ne')
  have left : Tendsto (fun j=>4*(1-s j^2)*(L j^(1/3:ℝ))^2) atTop (𝓝 (4*(L₀^(1/3:ℝ))^2)) := by
    simpa using ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (sL.pow 2))).mul (bL.pow 2) :
      Tendsto (fun j=>(4:ℝ)*(1-s j^2)*(L j^(1/3:ℝ))^2) atTop (𝓝 (4*(1-(0:ℝ)^2)*(L₀^(1/3:ℝ))^2)))
  have right : Tendsto (fun j=>(1+s j)^4*P j) atTop (𝓝 P₀) := by
    simpa using (((tendsto_const_nhds.add sL).pow 4).mul PL : Tendsto (fun j=>(1+s j)^4*P j) atTop (𝓝 ((1+(0:ℝ))^4*P₀)))
  have floor := le_of_tendsto_of_tendsto left right (pre.mono (fun j h=>
    (c30rContactIffRealConePrice (s j) (L j) (P j) h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h.2.2.2.2))
  have pp : 0<P₀ := lt_of_lt_of_le (by positivity) floor
  refine ⟨floor,pp,?_,(c30rContactIffRealConePrice 0 L₀ P₀ (le_refl _) (by norm_num) lp pp).mpr (by simpa using floor),?_⟩
  · simp only [c30rScaledPhysicalLapse,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,Real.sqrt_one,one_mul]
    positivity
  · exact ((Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (sL.pow 2))).mul bL).div
      (LL.mul (Real.continuous_sqrt.continuousAt.tendsto.comp PL)) (mul_ne_zero lp.ne' (Real.sqrt_pos.mpr pp).ne')

#print axioms c30rSharpMeasuredLapse
#print axioms c30rClosedContactPaysLimitingCone
end
end EMClassification.Tod4

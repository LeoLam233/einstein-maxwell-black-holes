import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Dx" => normActualOrdinaryPartial

/-- This derivative budget is for the product of the actual
reception-frame coefficient and an actual scalar tensor slot. The
factor's first and second derivatives both enter the metric jet. -/
theorem c30rTod5_the_literal_product_of_a_physical_metric_entry_and_its_own_coordinate_factor_has_the_true_bounded_first_and_second_jet
    (O:Set E)(Oo:IsOpen O)(z:E)(Z:z∈O)(p f:E→ℝ)
    (ps:ContDiffOn ℝ ∞ p O)(fs:ContDiffOn ℝ ∞ f O)
    (A B₀ B₁ B₂:ℝ)
    (P0:|p z|≤A)(P1:∀i:Ix4,|Dx p (eAxis i) z|≤A)
    (P2:∀i j:Ix4,|Dx (Dx p (eAxis i)) (eAxis j) z|≤A)
    (F0:|f z|≤B₀)(F1:∀i:Ix4,|Dx f (eAxis i) z|≤B₁)
    (F2:∀i j:Ix4,|Dx (Dx f (eAxis i)) (eAxis j) z|≤B₂):
    |p z*f z|≤A*B₀ ∧
      (∀i:Ix4,|Dx (fun y=>p y*f y) (eAxis i) z|≤A*(B₀+B₁)) ∧
      ∀i j:Ix4,|Dx (Dx (fun y=>p y*f y) (eAxis i)) (eAxis j) z|≤A*(B₀+2*B₁+B₂):=by
  have Ap:0≤A:=(abs_nonneg _).trans P0
  have nz:=Oo.mem_nhds Z
  have dp:DifferentiableAt ℝ p z:=(ps.contDiffAt nz).differentiableAt (by simp)
  have df:DifferentiableAt ℝ f z:=(fs.contDiffAt nz).differentiableAt (by simp)
  have prod {u v:ℝ}{K:ℝ}(a:|u|≤A)(b:|v|≤K):|u*v|≤A*K:=by
    rw [abs_mul]
    exact mul_le_mul a b (abs_nonneg _) Ap
  have first(w:E)(W:w∈O)(i:Ix4):
      Dx (fun y=>p y*f y) (eAxis i) w=Dx p (eAxis i) w*f w+p w*Dx f (eAxis i) w:=by
    have dp':DifferentiableAt ℝ p w:=(ps.contDiffAt (Oo.mem_nhds W)).differentiableAt (by simp)
    have df':DifferentiableAt ℝ f w:=(fs.contDiffAt (Oo.mem_nhds W)).differentiableAt (by simp)
    change fderiv ℝ (fun y=>p y*f y) w (eAxis i)=_
    have P := (dp'.hasFDerivAt.mul df'.hasFDerivAt).fderiv
    change fderiv ℝ (fun y:E=>p y*f y) w=_ at P
    rw [P,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    change _ = fderiv ℝ p w (eAxis i)*f w+p w*fderiv ℝ f w (eAxis i)
    ring
  refine ⟨prod P0 F0,?_ ,?_⟩
  · intro i
    rw [first z Z i]
    exact ((abs_add_le _ _).trans (add_le_add (prod (P1 i) F0) (prod P0 (F1 i)))).trans_eq (by ring)
  · intro i j
    let p₁:=Dx p (eAxis i)
    let f₁:=Dx f (eAxis i)
    have sp₁:ContDiffOn ℝ ∞ p₁ O:=
      ((ps.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply contDiffOn_const)
    have sf₁:ContDiffOn ℝ ∞ f₁ O:=
      ((fs.fderiv_of_isOpen Oo (m:=∞) (by simp)).clm_apply contDiffOn_const)
    have dp₁:DifferentiableAt ℝ p₁ z:=(sp₁.contDiffAt nz).differentiableAt (by simp)
    have df₁:DifferentiableAt ℝ f₁ z:=(sf₁.contDiffAt nz).differentiableAt (by simp)
    have eq:Dx (fun y=>p y*f y) (eAxis i)=ᶠ[𝓝 z](fun w:E=>p₁ w*f w+p w*f₁ w):=
      (Oo.eventually_mem Z).mono (fun w W=>first w W i)
    change |fderiv ℝ (Dx (fun y=>p y*f y) (eAxis i)) z (eAxis j)|≤_
    have P := ((dp₁.hasFDerivAt.mul df.hasFDerivAt).add (dp.hasFDerivAt.mul df₁.hasFDerivAt)).fderiv
    change fderiv ℝ (fun w:E=>p₁ w*f w+p w*f₁ w) z=_ at P
    rw [eq.fderiv_eq,P]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    change |(p₁ z*Dx f (eAxis j) z+f z*Dx p₁ (eAxis j) z)+
      (p z*Dx f₁ (eAxis j) z+f₁ z*Dx p (eAxis j) z)|≤_
    rw [mul_comm (f z),mul_comm (f₁ z)]
    have I: |p₁ z*Dx f (eAxis j) z+Dx p₁ (eAxis j) z*f z|≤A*B₁+A*B₀:=
      (abs_add_le _ _).trans (add_le_add (prod (P1 i) (F1 j)) (prod (P2 i j) F0))
    have J: |p z*Dx f₁ (eAxis j) z+Dx p (eAxis j) z*f₁ z|≤A*B₂+A*B₁:=
      (abs_add_le _ _).trans (add_le_add (prod P0 (F2 i j)) (prod (P1 j) (F1 i)))
    exact ((abs_add_le _ _).trans (add_le_add I J)).trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_product_of_a_physical_metric_entry_and_its_own_coordinate_factor_has_the_true_bounded_first_and_second_jet

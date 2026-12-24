import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ERNST_COMPLEX_NORMALIZED_SCALARS_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

def actualOuterErnstParameterEpsilon (B : ℝ) : ℝ := 1/(4096*(B^2+1))

def actualOuterErnstPhysicalParameterCompact (B : ℝ) : Set ActualOuterErnstAnnularComplexData :=
  ((closedBall (0:ℂ) 3 ∩ {z : ℂ | 1/4≤z.re}) ×ˢ (closedBall (0:ℂ) B)) ×ˢ
    Icc 0 (actualOuterErnstParameterEpsilon B)

theorem actualOuter_original_Ernst_pressure_parameter_room_is_compact (B : ℝ) :
    IsCompact (actualOuterErnstPhysicalParameterCompact B) := by
  have C : IsClosed {z : ℂ | 1/4≤z.re} := isClosed_le continuous_const Complex.continuous_re
  exact ((isCompact_closedBall (0:ℂ) 3).of_isClosed_subset
    (isClosed_closedBall.inter C) inter_subset_left).prod (isCompact_closedBall _ _) |>.prod isCompact_Icc

/-- A quantitative fixed chamber for the original complex data lies
strictly inside the domain of their reciprocal, real square root and
pressure quotient. No formal inverse at U=0 or Λ=0 is involved. -/
theorem actualOuter_original_Ernst_pressure_strict_on_physical_parameter_chamber
    (B : ℝ) (B0 : 0≤B) (x : ActualOuterErnstAnnularComplexData)
    (X : x∈actualOuterErnstPhysicalParameterCompact B) :
    x.1.1≠0 ∧
    0<actualOuterAnnularErnstScaleSquare (actualOuterAnnularErnstScalars x) ∧
    0<actualOuterAnnularErnstLapseCeiling (actualOuterAnnularErnstScalars x) := by
  rcases x with ⟨⟨u,w⟩,e⟩
  obtain ⟨⟨⟨U,A⟩,W⟩,e0,eb⟩ := X
  change 1/4≤u.re at A
  have U₁ : ‖u‖≤3 := by simpa only [mem_closedBall,dist_zero_right] using U
  have W₁ : ‖w‖≤B := by simpa only [mem_closedBall,dist_zero_right] using W
  have un : (1:ℝ)/4≤‖u‖ := A.trans ((le_abs_self _).trans (Complex.abs_re_le_norm u))
  have u0 : u≠0 := by
    intro E
    rw [E,norm_zero] at un
    norm_num at un
  let r := (u⁻¹).re
  let P := u⁻¹-(e:ℂ)
  let C := w/u
  have N0 := Complex.normSq_pos.mpr u0
  have ur : |u.re|≤3 := (Complex.abs_re_le_norm u).trans U₁
  have ui : |u.im|≤3 := (Complex.abs_im_le_norm u).trans U₁
  have N1 : Complex.normSq u≤18 := by
    rw [Complex.normSq_apply]
    have x := (abs_le.mp ur)
    have y := (abs_le.mp ui)
    nlinarith only [mul_nonneg (show 0≤3-u.re by linarith only [x.2]) (show 0≤3+u.re by linarith only [x.1]),
      mul_nonneg (show 0≤3-u.im by linarith only [y.2]) (show 0≤3+u.im by linarith only [y.1])]
  have rL : 1/72≤r := by
    dsimp only [r]
    rw [Complex.inv_re]
    apply (le_div_iff₀ N0).mpr
    linarith only [N1,A]
  have Pc : P.re=r-e := by simp [P,r,Complex.sub_re]
  have invE : 0<4096*(B^2+1) := by positivity
  have E : e*(4096*(B^2+1))≤1 := (le_div_iff₀ invE).mp eb
  have E₁ : e≤1/4096 := by nlinarith only [E,mul_nonneg e0 (sq_nonneg B)]
  have PL : 1/144≤P.re := by rw [Pc]; linarith only [rL,E₁]
  have Q : ‖C‖≤4*B := by
    dsimp only [C]
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr u0)).mpr
    have h := mul_le_mul_of_nonneg_left un (show 0≤4*B by positivity)
    linarith only [h,W₁]
  have QA : |C.re|≤4*B := (Complex.abs_re_le_norm C).trans Q
  have QB : |C.im|≤4*B := (Complex.abs_im_le_norm C).trans Q
  have S : C.re^2+C.im^2≤32*B^2 := by
    have x := abs_le.mp QA
    have y := abs_le.mp QB
    nlinarith only [mul_nonneg (show 0≤4*B-C.re by linarith only [x.2])
      (show 0≤4*B+C.re by linarith only [x.1]),mul_nonneg
      (show 0≤4*B-C.im by linarith only [y.2]) (show 0≤4*B+C.im by linarith only [y.1])]
  refine ⟨u0,?_,?_⟩
  · change 0<P.re^2+(-P.im)^2+e^2*(C.re^2+C.im^2-1)
    have Z : 0≤C.re^2+C.im^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have E₂ : e^2≤(1/4096:ℝ)^2 := pow_le_pow_left₀ e0 E₁ 2
    have P₂ : (1/144:ℝ)^2≤P.re^2 := pow_le_pow_left₀ (by norm_num) PL 2
    nlinarith only [E₂,P₂,sq_nonneg P.im,mul_nonneg (sq_nonneg e) Z]
  · change 0<P.re+e*(1-(C.re^2+C.im^2)/2)
    have Q := mul_le_mul_of_nonneg_left S e0
    nlinarith only [PL,E,Q,e0]

/-- The real smooth transformation acts on one compact set of
original normalized complex data together with an open room around
it, so all fixed finite Fréchet jets can be priced on this same set. -/
theorem actualOuter_actual_normalized_Ernst_has_common_smooth_pressure_room
    (B : ℝ) (B0 : 0≤B) :
    ∃ O : Set ActualOuterErnstAnnularComplexData,IsOpen O ∧
      actualOuterErnstPhysicalParameterCompact B⊆O ∧
      ContDiffOn ℝ ∞ (actualOuterAnnularErnstPressureFactors∘actualOuterAnnularErnstScalars) O := by
  let U := {v : ActualOuterErnstAnnularComplexData | v.1.1≠0}
  let W := {a : ActualOuterErnstAnnularData |
    0<actualOuterAnnularErnstScaleSquare a ∧ 0<actualOuterAnnularErnstLapseCeiling a}
  obtain ⟨Uo,UC⟩ := actualOuter_actual_ernst_annular_scalars_smooth_on_true_reciprocal_room
  obtain ⟨Wo,WC⟩ := actualOuter_actual_ernst_pressure_factor_room_smooth
  refine ⟨U∩actualOuterAnnularErnstScalars⁻¹'W,UC.continuousOn.isOpen_inter_preimage Uo Wo,?_,?_⟩
  · intro x X
    exact actualOuter_original_Ernst_pressure_strict_on_physical_parameter_chamber B B0 x X
  · exact WC.comp (UC.mono inter_subset_left) (fun _ X=> X.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_Ernst_pressure_parameter_room_is_compact
#print axioms EMClassification.Tod4.actualOuter_original_Ernst_pressure_strict_on_physical_parameter_chamber
#print axioms EMClassification.Tod4.actualOuter_actual_normalized_Ernst_has_common_smooth_pressure_room

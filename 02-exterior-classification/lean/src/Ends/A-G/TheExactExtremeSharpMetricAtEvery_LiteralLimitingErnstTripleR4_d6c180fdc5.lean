import C30RSeatEndsTheOriginalFiniteMetricVelocityAndThreeErnstColumnsOfOneTrueHorizontalSpacetimeChartReproduceItsActualNonlinearSharpTensorAndNonsingularValueRangeR3
import C30RSeatEndsTheGenuineCorotatingExtremeLimitReadsTheOriginalNegativeStationaryNormAndRankOneSharpMetricOnExactlyItsNativeAngularScreenWithoutChangingTheDriftR3
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "E₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


theorem the_true_field_book_stationary_covector_of_any_written_matrix_evaluates_on_its_original_axis
 (s:ℝ)(G:E→FourMatrix)(z:E)(v:E)(a b ψ:ℝ)(j:Ix4):
 originalSharpSpacetimeBookStationaryRow (originalSharpSpacetimeReadingBook s (G z) v a b ψ) j=
 chartB G z v (eAxis j):=by
 rw [chartB_eval]
 have he (k l:Ix4) : eAxis k l = if l=k then 1 else 0 := rfl
 simp only [originalSharpSpacetimeBookStationaryRow,originalSharpSpacetimeReadingBook,he,mul_ite,mul_one,mul_zero]
 simp [mul_comm]

theorem the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity
 (s:ℝ)(G:E→FourMatrix)(z:E)(v:E)(a b ψ:ℝ):
 originalSharpSpacetimeBookStationaryNorm (originalSharpSpacetimeReadingBook s (G z) v a b ψ)= -chartB G z v v:=by
 unfold originalSharpSpacetimeBookStationaryNorm originalSharpSpacetimeBookStationaryRow
 simp only [originalSharpSpacetimeReadingBook,chartB_eval,Finset.mul_sum]
 apply congrArg Neg.neg
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi;apply Finset.sum_congr rfl;intro j hj;ring

/-- This is a field on the SAME original angle, not a different stationary cap. -/
def originalExtremeSharpHorizonSlot
 (g:Y→L[ℝ]Y→L[ℝ]ℝ)(Γ r:ℝ)(W V:Y)(s e b ψ:ℝ)(i j:Ix4):ℝ:=
 let f:= -(g V V)
 let l:=(1-s)/(1+s)
 let q:=1-l*f
 let u:=(1-f+e^2+b^2)/2
 let d:=(u+s*(1-u))^2+((s-1)*ψ/2)^2
 let L:=(d/q)^(-(2/3):ℝ)*d
 let γ':=g-(l*(2-l*f)/q^2) • ((g V).smulRight (g V))
 actualNHDegenerateStaticTimeModel (L • γ') (L*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))

theorem the_original_Ernst_deformation_of_a_written_extreme_normal_form_is_its_same_true_rank_one_angular_screen_in_every_spacetime_slot
 (G:Cov2)(z:E)(g:Y→L[ℝ]Y→L[ℝ]ℝ)(Γ r:ℝ)(W V:Y)
 (native:∀H lmb:ℝ,
 let ξ:=V.1 • eAxis 2+V.2 • eAxis 3
 let norm:= -(chartB G z ξ ξ)
 let c:=lmb*(2-lmb*norm)/(1-lmb*norm)^2
 let γ':=g-c • ((g V).smulRight (g V))
 norm= -(g V V) ∧ (∀i:Ix4, let a:=originalLinearPhaseReading (eAxis i)
   chartB G z ξ (eAxis i)=g V (a.2.2+(r*a.1) • W)) ∧
 ∀i j:Ix4,H*(G z i j-c*chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j))=
  actualNHDegenerateStaticTimeModel (H • γ') (H*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)))
 (s a b ψ:ℝ)(i j:Ix4):
 let ξ:=V.1 • eAxis 2+V.2 • eAxis 3
 let B:=originalSharpSpacetimeReadingBook s (G z) ξ a b ψ
 actualSharpEightValue (originalSharpSpacetimeBookEight i j B)=originalExtremeSharpHorizonSlot g Γ r W V s a b ψ i j:=by
 intro ξ B
 let p:=originalSharpSpacetimeBookEight i j B
 let f:= -(g V V)
 let lam:=(1-s)/(1+s)
 let q₀:=1-lam*f
 let u:=(1-f+a^2+b^2)/2
 let d:=(u+s*(1-u))^2+((s-1)*ψ/2)^2
 let L:=(d/q₀)^(-(2/3):ℝ)*d
 let c:=lam*(2-lam*f)/q₀^2
 have row(k:Ix4):originalSharpSpacetimeBookStationaryRow B k=chartB G z ξ (eAxis k):=
   the_true_field_book_stationary_covector_of_any_written_matrix_evaluates_on_its_original_axis s G z ξ a b ψ k
 have norm:originalSharpSpacetimeBookStationaryNorm B= -(chartB G z ξ ξ):=
   the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity s G z ξ a b ψ
 have geom:=native L lam
 have nf: -(chartB G z ξ ξ)=f:=geom.1
 have p1:p 1=f:=norm.trans nf
 have ph:actualSharpEightLambda p=lam:=rfl
 have pq:actualSharpEightQ p=q₀:=by change 1-actualSharpEightLambda p*p 1=1-lam*f;rw [ph,p1]
 have pd:actualSharpEightD p=d:=by
  change ((1-p 1+a^2+b^2)/2+s*(1-(1-p 1+a^2+b^2)/2))^2+((s-1)*ψ/2)^2=_
  rw [p1]
 have pc:actualSharpEightLambda p*(2-actualSharpEightLambda p*p 1)/(actualSharpEightQ p)^2=c:=by rw [ph,p1,pq]
 have hx: L*(G z i j-c*chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j))=
  actualNHDegenerateStaticTimeModel (L • (g-c • ((g V).smulRight (g V)))) (L*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)):=by
  have h:=geom.2.2 i j
  change L*(G z i j-(lam*(2-lam*(-chartB G z ξ ξ))/(1-lam*(-chartB G z ξ ξ))^2)*chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j))=_ at h
  change L*(G z i j-(lam*(2-lam*(-chartB G z ξ ξ))/(1-lam*(-chartB G z ξ ξ))^2)*chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j))=
   actualNHDegenerateStaticTimeModel (L • (g-((lam*(2-lam*(-chartB G z ξ ξ))/(1-lam*(-chartB G z ξ ξ))^2)) • ((g V).smulRight (g V)))) (L*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)) at h
  simp only [nf] at h
  exact h
 change (actualSharpEightD p/actualSharpEightQ p)^(-(2/3):ℝ)*actualSharpEightD p*
   (G z i j-(actualSharpEightLambda p*(2-actualSharpEightLambda p*p 1)/(actualSharpEightQ p)^2)*
     (originalSharpSpacetimeBookStationaryRow B i*originalSharpSpacetimeBookStationaryRow B j))=_
 rw [pc,pd,pq,row i,row j]
 change L*(G z i j-c*(chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j)))=
    actualNHDegenerateStaticTimeModel (L • (g-c • ((g V).smulRight (g V)))) (L*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))
 simpa only [mul_assoc] using hx

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_Ernst_deformation_of_a_written_extreme_normal_form_is_its_same_true_rank_one_angular_screen_in_every_spacetime_slot

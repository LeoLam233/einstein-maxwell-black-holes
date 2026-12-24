import C30RSeat03NativeSharpRoom
open Set Filter Function Matrix
open scoped BigOperators Matrix Topology ContDiff
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

/-- Coordinates here are ordinary Fin-four coordinates, not reciprocal fields
or independent metric coefficients. All contractions use the SAME ambient
bilinear form and the differential of the SAME physical corner map. -/
theorem c30r_same_measured_tangent_vector_pays_both_covector_and_square
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](B:X→L[ℝ]X→L[ℝ]ℝ)
    (J:V4→L[ℝ]X) (v:V4) :
    let g:R4:=fun i j=>B (J (Pi.single i 1)) (J (Pi.single j 1))
    let k:=J v
    g *ᵥ v=(fun i=>B (J (Pi.single i 1)) k) ∧ sharpNorm g v= -(B k k):=by
  intro g k
  have axis (x:V4): (∑ i:Ix4,x i • J (Pi.single i 1))=J x:=by
    have E: (∑i:Ix4,x i • (Pi.single i (1:ℝ)))=x:=by
      ext j
      simp [Finset.sum_apply,Pi.single_apply,apply_ite]
    calc
      _=J (∑i:Ix4,x i • (Pi.single i (1:ℝ))):=by simp
      _=J x:=by rw [E]
  have left (i:Ix4): (g *ᵥ v) i=B (J (Pi.single i 1)) k:=by
    change ∑j:Ix4,B (J (Pi.single i 1)) (J (Pi.single j 1))*v j=B (J (Pi.single i 1)) (J v)
    rw [←axis v]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  refine ⟨funext left,?_⟩
  unfold sharpNorm;congr 1
  change (∑i:Ix4,v i*((g *ᵥ v) i))=B (J v) k
  rw [←axis v]
  simp [left,ContinuousLinearMap.sum_apply]

theorem c30r_actual_covariant_family_agrees_with_its_historical_horizontal_four_matrix_when_read_in_a_true_tangent_basis
    (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f u v t:C30RCornerCoord→ℝ)
    (z:C30RCornerCoord)(s:ℝ)(T:V4)(fk:f z=sharpNorm (G z) T)(ki:K z=G z *ᵥ T):
    c30rNativeEndSharp G K f u v t s z=
    horizontalSharpMetric (G z) T (c30rEndSharpEll s) (c30rEndSharpFactor s (f z) (u z) (v z) (t z)):=by
  ext i j
  simp only [c30rNativeEndSharp,horizontalSharpMetric,horizontalSharpBase,rankTerm_slot,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul,fk,ki]

theorem c30r_native_sharp_from_its_two_actual_foot_columns_derives_closed_interval_corner_trace_and_both_denominators
    (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f u v t:C30RCornerCoord→ℝ)
    (s:ℝ)(z:C30RCornerCoord)(C:ℝ)(h:Matrix (Fin 2) (Fin 2) ℝ)(y:Fin 2→ℝ)
    (c:0<C)(hs:h.transpose=h)(h0:0<h 0 0)(hd:0<h.det)
    (g:G z=c30rRindlerCov C 1 1 h)(fk:f z=sharpNorm (G z) (c30rScreenKilling y))
    (ki:K z=G z *ᵥ (c30rScreenKilling y))(s0:0≤s)(s1:s≤1) :
    let ell:=c30rEndSharpEll s
    let q:=sharpQ ell (f z)
    let A:=c30rEndSharpFactor s (f z) (u z) (v z) (t z)
    let m:=c30rSharpScreen h y (sharpC ell (f z)/q^2) A
    1≤q ∧ (1/4:ℝ)≤c30rEndSharpD s (f z) (u z) (v z) (t z) ∧ 0<A*C ∧ 0<m.det ∧
      m.det=(A^2/q^2)*h.det ∧ c30rNativeEndSharp G K f u v t s z=c30rRindlerCov (A*C) 1 1 m:=by
  intro ell q A m
  have pay:=c30r_the_original_projective_conformal_law_pays_its_own_sharp_normal_factor_and_screen_trace_all_the_way_to_zero
    G (fun _=>c30rScreenKilling y) u v t s z C h y c hs h0 hd g rfl s0 s1
  have eq:=c30r_actual_covariant_family_agrees_with_its_historical_horizontal_four_matrix_when_read_in_a_true_tangent_basis
    G K f u v t z s _ fk ki
  dsimp only [q,A,m,ell]
  rw [eq,fk]
  exact pay
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_same_measured_tangent_vector_pays_both_covector_and_square
#print axioms EMClassification.Tod4.c30r_native_sharp_from_its_two_actual_foot_columns_derives_closed_interval_corner_trace_and_both_denominators

import C30RTod6OrdinaryGaussianFourRealFluxRows
import C30RTod6SamePhysicalFiniteFaceFourMixedForms
import C30RSeatEndsInEveryTruePositiveRescaledEndRoomTheSameOriginalHodgeMarkAndGenuineStationaryVelocityReadBothLiteralMaxwellCorrectedKomarTensorsOnAllAngularAndNormalColumnsR2
import C30RTod6UnequalPositiveUnits

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford Tod3.Recovery
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "D4" => Matrix Ix4 Ix4 ℝ
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear

local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


/-- A compact angular portion of one signed receiving room has a single
quantitative first-order bound on the transverse error. This uses the actual
derivative of a finite family of physical coefficient matrices, not a separate
limiting chart for each point. -/
theorem c30rTod6_compact_subset_gets_one_local_derivative_bound
 {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z][ProperSpace Z]
 {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
 (U K:Set Z)(ou:IsOpen U)(kc:IsCompact K)(ku:K⊆U)(f:Z→Y)(sm:ContDiffOn ℝ ∞ f U):
 ∃r>0,∃L≥0,∀q∈K,∀z:Z,‖z-q‖≤r→z∈U∧‖f z-f q‖≤L*‖z-q‖:=by
 classical
 let add : Z×Z→Z:=fun x=>x.1+x.2
 have ca:Continuous add:=continuous_fst.add continuous_snd
 have incl:K×ˢ({0}:Set Z)⊆add ⁻¹' U:=by
  rintro ⟨q,e⟩ ⟨hq,he⟩
  have ze:e=0:=Set.mem_singleton_iff.mp he
  simpa [add,ze] using ku hq
 have co:IsCompact ({0}:Set Z):=isCompact_singleton
 obtain ⟨T,W,_,ow,kw,ww,tw⟩:=generalized_tube_lemma kc co (ou.preimage ca) incl
 have w0:(0:Z)∈W:=ww (Set.mem_singleton (0:Z))
 obtain ⟨d,dp,ballW⟩:=Metric.mem_nhds_iff.mp (ow.mem_nhds w0)
 let r:=d/2
 have rp:0<r:=half_pos dp
 let A:=add '' (K×ˢMetric.closedBall (0:Z) r)
 have ac:IsCompact A:=(kc.prod (isCompact_closedBall (0:Z) r)).image ca
 have au:A⊆U:=by
  rintro _ ⟨⟨q,e⟩,⟨hq,he⟩,rfl⟩
  have ee:e∈Metric.ball (0:Z) d:=(Metric.mem_closedBall.mp he).trans_lt (half_lt_self dp)
  exact tw ⟨kw hq,ballW ee⟩
 have dc:ContinuousOn (fun t:Z=>‖fderiv ℝ f t‖) A:=
  fun x hx=>(((sm.contDiffAt (ou.mem_nhds (au hx))).fderiv_right (m:=∞) (by simp)).continuousAt.norm).continuousWithinAt
 obtain ⟨b,ub⟩:=(ac.image_of_continuousOn dc).bddAbove
 let L:=max 0 b
 refine ⟨r,rp,L,le_max_left _ _,?_⟩
 intro q hq z dist
 have all:Metric.closedBall q r⊆A:=by
  intro y hy
  refine ⟨(q,y-q),⟨hq,?_⟩,?_⟩
  · change y-q∈Metric.closedBall (0:Z) r
    simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hy
  · dsimp [add];abel
 have D:∀y∈Metric.closedBall q r,DifferentiableAt ℝ f y:=
  fun y hy=>(sm.contDiffAt (ou.mem_nhds (au (all hy)))).differentiableAt (by simp)
 have bound:∀y∈Metric.closedBall q r,‖fderiv ℝ f y‖≤L:=
  fun y hy=>(ub (mem_image_of_mem _ (all hy))).trans (le_max_right _ _)
 have iz:z∈Metric.closedBall q r:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using dist
 exact ⟨au (all iz),(convex_closedBall q r).norm_image_sub_le_of_norm_fderiv_le D bound (Metric.mem_closedBall_self rp.le) iz⟩

theorem c30rTod6_four_unchanged_mixed_field_rows_are_uniformly_first_order_on_each_compact_angular_part_of_one_fixed_signed_room
 (A:Fin 4→Cov2)(U K:Set E)(uo:IsOpen U)(kc:IsCompact K)(ku:K⊆U)
 (gs:∀h i j,ContDiffOn ℝ ∞ (fun z=>A h z i j) U)
 (zero:∀h q,q∈K→∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→chartB (A h) q n t=0):
 ∃r>0,∃L≥0,∀q∈K,∀z:E,‖z-q‖≤r→z∈U∧
 ∀h:Fin 4,‖chartB (A h) z‖≤L ∧ ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 |chartB (A h) z n t|≤L*‖z-q‖*‖n‖*‖t‖:=by
 let B:E→(Fin 4→E→L[ℝ]E→L[ℝ]ℝ):=fun z h=>chartB (A h) z
 have sm:ContDiffOn ℝ ∞ B U:=contDiffOn_pi.mpr (fun h=>actual_chartMetricCLM_smooth (A h) U (gs h))
 obtain ⟨r,rp,L,lp,data⟩:=c30rTod6_compact_subset_gets_one_local_derivative_bound U K uo kc ku B sm
 have bK:ContinuousOn (fun q:E=>‖B q‖) K:=(sm.continuousOn.mono ku).norm
 obtain ⟨M,bM⟩:=(kc.image_of_continuousOn bK).bddAbove
 let C:=max L (M+L*r)
 have cl:L≤C:=le_max_left _ _
 refine ⟨r,rp,C,lp.trans cl,?_⟩
 intro q hq z rz
 obtain ⟨zu,b⟩:=data q hq z rz
 refine ⟨zu,?_⟩
 intro h
 have zeroBound:‖chartB (A h) z‖≤C:=by
  have scalar:‖B z‖-‖B q‖≤‖B z-B q‖:=norm_sub_norm_le (B z) (B q)
  have mq:‖B q‖≤M:=bM (mem_image_of_mem _ hq)
  calc ‖chartB (A h) z‖≤‖B z‖:=norm_le_pi_norm (B z) h
       _≤M+L*r:=by linarith only [scalar,b,mq,mul_le_mul_of_nonneg_left rz lp]
       _≤C:=le_max_right _ _
 refine ⟨zeroBound,?_⟩
 intro n t n2 n3 t0 t1
 have van:=zero h q hq n t n2 n3 t0 t1
 let diff:E→L[ℝ]E→L[ℝ]ℝ:=B z h-B q h
 have cmp:‖diff‖≤C*‖z-q‖:=(norm_le_pi_norm ((B z)-(B q)) h).trans (b.trans (mul_le_mul_of_nonneg_right cl (norm_nonneg _)))
 have val:diff n t=chartB (A h) z n t:=by
  change (chartB (A h) z n t-chartB (A h) q n t)=_
  rw [van,sub_zero]
 rw [←val,←Real.norm_eq_abs]
 calc ‖diff n t‖≤‖diff n‖*‖t‖ :=(diff n).le_opNorm t
      _≤(‖diff‖*‖n‖)*‖t‖:=mul_le_mul_of_nonneg_right (diff.le_opNorm n) (norm_nonneg _)
      _≤(C*‖z-q‖)*‖n‖*‖t‖:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp (norm_nonneg _)) (norm_nonneg _)

/-- Quantitative receiving-end assertion in original physical units and one
preassigned exterior orientation. The row index is exactly F,*F,dTflat,*dTflat. -/
def c30rTod6UniformFourTruePhysicalFluxes
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(X:E→M)(p:E):Prop:=
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 ∃ρ>0,∀K:Set E,IsCompact K→K⊆Metric.ball p ρ→(∀q∈K,q 0=0∧q 1=0)→
 ∃r>0,∃L≥0,∀q∈K,∀z:E,‖z-q‖≤r→0<z 0→0<z 1→X z∈H.outside∧
 ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull X (B j)) z‖≤L ∧
 ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 |chartB (restMassActualNativeSpacetimeTensorPull X (B j)) z n t|≤L*‖z-q‖*‖n‖*‖t‖

private theorem c30rTod6_operator_is_fixed_by_the_matrix_at_this_very_event
 (a b:Cov2)(z:E)(eq:a z=b z):chartB a z=chartB b z:=by
  apply ContinuousLinearMap.ext
  intro n
  apply ContinuousLinearMap.ext
  intro t
  rw [chartB_eval,chartB_eval,eq]

theorem c30rTod6_one_genuine_constant_controls_all_four_original_physical_fluxes_on_a_compact_angular_piece_of_one_signed_receiving_chart
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(X:E→M)(g F:Cov2)(v:E→E)
 (O:Opens E)(p:E)(po:p∈O)(p0:p 0=0)(p1:p 1=0)(nd:∀z∈O,(g z).det<0)
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (fs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>F z i j) O)(vs:ContDiffOn ℝ ∞ v O)
 (ax:∀q∈O,q 0=0→q 1=0→c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g v) q)
 (real:∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
  g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z ∧
  mfderiv STModel STModel X z (v z)=H.T (X z) ∧
  writtenKillingTwo g v z=restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun q=>H.g q (H.T q))) z):
 c30rTod6UniformFourTruePhysicalFluxes H o X p:=by
 classical
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 change ∃ρ>0,∀K:Set E,IsCompact K→K⊆Metric.ball p ρ→(∀q∈K,q 0=0∧q 1=0)→
 ∃r>0,∃L≥0,∀q∈K,∀z:E,‖z-q‖≤r→0<z 0→0<z 1→X z∈H.outside∧
 ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull X (B j)) z‖≤L ∧
 ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 |chartB (restMassActualNativeSpacetimeTensorPull X (B j)) z n t|≤L*‖z-q‖*‖n‖*‖t‖
 obtain ⟨ρ,rp,sub⟩:=Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds po)
 let U:=Metric.ball p ρ
 let D:Set E:=U∩{z:E|0<z 0 ∧ 0<z 1}
 have du:D⊆O:=fun _ z=>sub z.1
 have od:IsOpen D:=Metric.isOpen_ball.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have cd:Convex ℝ D:=(convex_ball p ρ).inter (((convex_Ioi (0:ℝ)).linear_preimage (axisRead 0).toLinearMap).inter ((convex_Ioi (0:ℝ)).linear_preimage (axisRead 1).toLinearMap))
 have cl:p∈closure D:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room U Metric.isOpen_ball p (Metric.mem_ball_self rp) p0.ge p1.ge
 obtain ⟨y,yD⟩:D.Nonempty:=by by_contra h;rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at cl;exact cl
 have good(z:E)(hz:z∈D):=real z (du hz) hz.2.1 hz.2.2
 have live:MapsTo X D H.outside:=fun w h=>(good w h).2.1
 have xm:ContMDiffOn STModel STModel ∞ X D:=fun w h=>(good w h).1.contMDiffWithinAt
 have det(z:E)(hz:z∈D):(restMassActualNativeSpacetimeTensorPull X H.g z).det<0:=by rw [←(good z hz).2.2.1];exact nd z (du hz)
 obtain ⟨s,sgn,oldK,fx,kx,_,_⟩:=the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign H o (fun _=>0) (fun _=>0) X D od cd.isPreconnected y yD xm live v (vs.mono du)
   (fun z hz=>(good z hz).2.2.2.2.1) det
 let h:=writtenKillingTwo g v
 let A:Fin 4→Cov2:=![F,writtenFixedHodge g F s,h,writtenFixedHodge g h s]
 have ks(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>h y i j) O:=by
  intro y oy
  have one(k:Ix4):ContDiffAt ℝ ∞ (fun z=>writtenKillingOne g v z k) y:=
   (((((actual_chartMetricCLM_smooth g O gs) y oy).contDiffAt (O.isOpen.mem_nhds oy)).clm_apply
      (vs.contDiffAt (O.isOpen.mem_nhds oy))).clm_apply contDiffAt_const)
  have jet(k l:Ix4):ContDiffAt ℝ ∞ (fun z=>chartPartial (fun u=>writtenKillingOne g v u k) z l) y:=
    ((one k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact ((jet j i).sub (jet i j)).contDiffWithinAt
 have sm(j:Fin 4)(i l:Ix4):ContDiffOn ℝ ∞ (fun z=>A j z i l) U:=by
  fin_cases j
  · exact (fs i l).mono sub
  · exact (norm_actual_written_fixed_Hodge_coefficients_CTop_on O g F s gs fs nd i l).mono sub
  · exact (ks i l).mono sub
  · exact (norm_actual_written_fixed_Hodge_coefficients_CTop_on O g h s gs ks nd i l).mono sub
 let G₀:=restMassActualNativeSpacetimeTensorPull X H.g
 let F₀:=restMassActualNativeSpacetimeTensorPull X H.F
 have eq(j:Fin 4)(z:E)(zd:z∈D):A j z=restMassActualNativeSpacetimeTensorPull X (B j) z:=by
  have gm:g z=G₀ z:=(good z zd).2.2.1
  have fm:F z=F₀ z:=(good z zd).2.2.2.1
  have h0:h z=restMassActualNativeSpacetimeTensorPull X K₂ z:=(good z zd).2.2.2.2.2
  have km:h z=writtenKillingTwo G₀ v z:=h0.trans (oldK zd).symm
  fin_cases j
  · exact fm
  · calc writtenFixedHodge g F s z=writtenFixedHodge G₀ F₀ s z:=by simp only [writtenFixedHodge_eq_physical,gm,fm]
         _=_:=fx zd
  · exact h0
  · calc writtenFixedHodge g h s z=writtenFixedHodge G₀ (writtenKillingTwo G₀ v) s z:=by simp only [writtenFixedHodge_eq_physical,gm,km]
         _=_:=kx zd
 refine ⟨ρ,rp,?_⟩
 intro K kC kU kA
 have zero(j:Fin 4)(q:E)(hq:q∈K)(n t:E)(n2:n 2=0)(n3:n 3=0)(t0:t 0=0)(t1:t 1=0):chartB (A j) q n t=0:=by
  obtain ⟨q0,q1⟩:=kA q hq
  have u:=ax q (sub (kU hq)) q0 q1 s sgn n t n2 n3 t0 t1
  fin_cases j
  · exact u.1
  · exact u.2.1
  · exact u.2.2.1
  · exact u.2.2.2
 obtain ⟨r,rpos,L,Lpos,bound⟩:=c30rTod6_four_unchanged_mixed_field_rows_are_uniformly_first_order_on_each_compact_angular_part_of_one_fixed_signed_room A U K Metric.isOpen_ball kC kU sm zero
 refine ⟨r,rpos,L,Lpos,?_⟩
 intro q hq z zq za zb
 obtain ⟨zu,price⟩:=bound q hq z zq
 have zd:z∈D:=⟨zu,za,zb⟩
 refine ⟨live zd,?_⟩
 intro j
 have operator : chartB (A j) z=chartB (restMassActualNativeSpacetimeTensorPull X (B j)) z :=
   c30rTod6_operator_is_fixed_by_the_matrix_at_this_very_event _ _ z (eq j z zd)
 rw [←operator]
 exact price j

theorem c30rTod6_one_original_mixed_angular_room_controls_its_four_real_oriented_measurements_on_every_compact_portion_of_its_common_face
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(Y:Ω×C→M)(κ η T a d:ℝ)(ep:0<η)(gt:1<a)(dp:0<d)
 (Φ:ℝ×C→C)(fc:Continuous Φ)(id₀:∀y,Φ (0,y)=y)
 (act:∀q∈truePositiveNormalSquare η,∀s:ℝ,
    (Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2)∈truePositiveNormalSquare η→∀y,
    Y ((Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2),Φ (s,y))=H.flow.eval s (Y (q,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y)):
 let p:=c30rTod5LiftArmScreen (A.θ i)
 c30rTod6UniformFourTruePhysicalFluxes H o A.X p:=by
 classical
 intro p
 let P:=fun w:ℝ×Ω=>A.θ (Φ (w.1,A.θ.symm w.2))
 let v:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 let g:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
 let f:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
 obtain ⟨U,pu,_,_,_,_,inv,_,_,_,_⟩:=
   the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side H Y κ T a d gt dp i A ret
 obtain ⟨E₀,eo,pe,_,st,_,_⟩:=
   the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep Φ fc id₀ act i A
 obtain ⟨W,pw,wa,_,nd,sm,vs,real⟩:=
   c30rTod6_the_original_positive_wedge_of_an_actual_mixed_finite_end_supplies_four_electromagnetic_and_Komar_mixed_zero_rows_even_at_its_omitted_angular_foot H Y κ η T a d ep gt dp Φ fc id₀ act i A ret
 let O:Opens E:=W ⊓ ⟨E₀,eo⟩
 have po:p∈O:=⟨pw,pe⟩
 have ow:(O:Set E)⊆W:=fun _ h=>h.1
 have gs(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>g z k l) O:=(sm k l).1.mono ow
 have fs(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>f z k l) O:=(sm k l).2.mono ow
 have sv:ContDiffOn ℝ ∞ v O:=vs.mono ow
 have par(z:E)(hz:z∈O):Rr (v z)=v (Rr z):=
   c30rTod6_the_original_stationary_generator_is_even_as_a_vector_on_the_true_signed_mixed_room κ P z (st z hz.2)
 have all(q:E)(hq:q∈O)(q0:q 0=0)(q1:q 1=0):c30rTod6PhysicalEndMixedRows g f (writtenKillingTwo g v) q:=by
  have rho:actualGraphNormalRadius q=0:=by simp [actualGraphNormalRadius,q0,q1]
  have qr:Rr q=q:=actualFaceReflectLinear_fixes_axis q rho
  have sk:=c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center g v O O.isOpen q hq qr inv.1 par gs sv
  exact c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent g f (writtenKillingTwo g v) q (nd q hq.1)
   (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g q qr inv.1)
   (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis f q qr inv.2) sk
 have axis:=A.origin p (A.foot i A.center)
 exact c30rTod6_one_genuine_constant_controls_all_four_original_physical_fluxes_on_a_compact_angular_piece_of_one_signed_receiving_chart H o A.X g f v O p po axis.1 axis.2 (fun z hz=>nd z hz.1) gs fs sv all
    (fun z hz za zb=>⟨(A.positive_room z (wa hz.1) za zb).1.1,real z hz.1 za zb⟩)

theorem c30rTod6_one_original_ordinary_positive_gravity_end_controls_all_four_physical_oriented_fluxes_over_every_compact_piece_of_each_of_its_signed_angular_rooms
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}(o:ActualOrientationOn H.outside)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,c30rTod6UniformFourTruePhysicalFluxes H o (actualArmSpacetimeRead J κ i) (nativeArmOriginalCenter i):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,U,pu,_,all,nd,sm,vs,real⟩:=c30rTod6_the_one_genuine_positive_ordinary_Gaussian_room_has_vanishing_measured_Maxwell_dual_and_Komar_mixed_rows_in_its_own_original_positive_exterior R c up T tp D ch u V N κ kp model i
 let p:=nativeArmOriginalCenter i
 let v:=genuineMaterialActionGenerator (originalSignedAngularBoostInTheTrueMaterialPlane up κ (fun w:ℝ×↥c.val=>D.P.eval w.1 w.2) i)
 let g:=actualFaceNullBlendedMetric A.G
 let f:=actualFaceNullBlendedMetric A.F
 have p0:p 0=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have p1:p 1=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 exact c30rTod6_one_genuine_constant_controls_all_four_original_physical_fluxes_on_a_compact_angular_piece_of_one_signed_receiving_chart H o (actualArmSpacetimeRead J κ i) g f v U p pu p0 p1 nd (fun j l=>(sm j l).1) (fun j l=>(sm j l).2) vs all real

/-- Actual moving normals and screen coordinates need only approach their
normal/screen projections at the same end, not lie in the split subspaces at
positive radius. -/
theorem c30rTod6_true_moving_columns_have_the_sum_of_the_reference_flux_and_the_two_measured_column_errors
 (B:E→L[ℝ]E→L[ℝ]ℝ)(n t N T:E)(L h:ℝ)(op:‖B‖≤L)(base:|B n t|≤h):
 |B N T|≤h+L*‖N-n‖*‖T‖+L*‖n‖*‖T-t‖:=by
 have add:B N T=(B n t+B (N-n) T)+B n (T-t):=by
  simp only [map_sub,_root_.sub_apply];ring
 have ctl(a b:E):|B a b|≤L*‖a‖*‖b‖:=by
  rw [←Real.norm_eq_abs]
  exact ((B a).le_opNorm b).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm a).trans (mul_le_mul_of_nonneg_right op (norm_nonneg _))) (norm_nonneg _))
 rw [add]
 calc |B n t+B (N-n) T+B n (T-t)|≤|B n t+B (N-n) T|+|B n (T-t)|:=abs_add_le _ _
      _≤(|B n t|+|B (N-n) T|)+|B n (T-t)|:=add_le_add (abs_add_le _ _) (le_refl _)
      _≤h+L*‖N-n‖*‖T‖+L*‖n‖*‖T-t‖:=add_le_add (add_le_add base (ctl _ _)) (ctl _ _)

/-- The tube distance at the foot with unchanged angular columns is bounded
by a universal multiple of the original positive normal sum |A|+|B|. -/
theorem c30rTod6_no_chamber_change_is_needed_to_read_the_original_two_normal_radii_in_the_compact_flux_bound
 (z:E):‖z-c30rTod5LiftArmScreen (z 2,z 3)‖≤
 (max ‖eAxis 0‖ ‖eAxis 1‖)*(|z 0|+|z 1|):=by
 have split:z-c30rTod5LiftArmScreen (z 2,z 3)=z 0 • eAxis 0+z 1 • eAxis 1:=by
  apply PiLp.ext;intro j
  fin_cases j <;> simp [c30rTod5LiftArmScreen,eAxis]
 rw [split]
 calc ‖z 0 • eAxis 0+z 1 • eAxis 1‖≤‖z 0 • eAxis 0‖+‖z 1 • eAxis 1‖:=norm_add_le _ _
      _=|z 0| * ‖eAxis 0‖+|z 1| * ‖eAxis 1‖:=by simp only [norm_smul,Real.norm_eq_abs]
      _≤|z 0| * (max ‖eAxis 0‖ ‖eAxis 1‖)+|z 1| * (max ‖eAxis 0‖ ‖eAxis 1‖):=
       add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _=_:=by ring

/-- Exact all-four-field estimate on a finite material cover, in an assigned
physical orientation and the original spacetime events. -/
def c30rTod6FiniteOriginalFluxAtlas
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(Y:Ω×C→M)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(V:C→Set C):Prop:=
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 ∃W:C→Set C,∃N:Finset C,∃δ>0,∃L≥0,
 (∀i,IsOpen (W i)∧i∈W i∧W i⊆V i) ∧ (∀y,∃i∈N,y∈W i) ∧
 ∀i∈N,∀y∈W i,let q:=c30rTod5LiftArmScreen ((θ i) y)
 ∀z:E,‖z-q‖≤δ→0<z 0→0<z 1→(z 2,z 3)=(θ i) y→
 X i z=Y ((z 0,z 1),y) ∧ X i z∈H.outside ∧
 ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z‖≤L ∧
 ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 |chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z n t|≤L*‖z-q‖*‖n‖*‖t‖

private theorem c30rTod6_compact_material_cover_assembles_actual_oriented_fluxes
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(Y:Ω×C→M)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(V:C→Set C)(O:C→Opens E)
 (base:∀i,IsOpen (V i)∧i∈V i∧V i⊆(θ i).source)
 (center:∀i,c30rTod5LiftArmScreen ((θ i) i)∈O i)
 (real:∀i z,z∈O i→0<z 0→0<z 1→X i z=Y ((z 0,z 1),(θ i).symm (z 2,z 3)))
 (localEstimate:∀i,c30rTod6UniformFourTruePhysicalFluxes H o (X i) (c30rTod5LiftArmScreen ((θ i) i))):
 c30rTod6FiniteOriginalFluxAtlas H o Y θ X V:=by
 classical
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 change ∃W:C→Set C,∃N:Finset C,∃δ>0,∃L≥0,
 (∀i,IsOpen (W i)∧i∈W i∧W i⊆V i) ∧ (∀y,∃i∈N,y∈W i) ∧
 ∀i∈N,∀y∈W i,let q:=c30rTod5LiftArmScreen ((θ i) y)
 ∀z:E,‖z-q‖≤δ→0<z 0→0<z 1→(z 2,z 3)=(θ i) y→
 X i z=Y ((z 0,z 1),y) ∧ X i z∈H.outside ∧
 ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z‖≤L ∧
 ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 |chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z n t|≤L*‖z-q‖*‖n‖*‖t‖
 let q(i y:C):E:=c30rTod5LiftArmScreen ((θ i) y)
 have localRad(i:C):
  ∃ρ>0,∀K:Set E,IsCompact K→K⊆Metric.ball (q i i) ρ→(∀p∈K,p 0=0∧p 1=0)→
  ∃r>0,∃L≥0,∀p∈K,∀z:E,‖z-p‖≤r→0<z 0→0<z 1→X i z∈H.outside∧
  ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z‖≤L ∧
  ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
   |chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z n t|≤L*‖z-p‖*‖n‖*‖t‖:=localEstimate i
 choose ρ pr tab using localRad
 choose u up ball using fun i:C=>Metric.mem_nhds_iff.mp ((O i).isOpen.mem_nhds (center i))
 let h(i:C):=min (ρ i) (u i)/3
 have hp(i:C):0<h i:=div_pos (lt_min (pr i) (up i)) (by norm_num)
 have low(i:C):h i<ρ i∧h i+h i<u i:=by
  have l:=min_le_left (ρ i) (u i)
  have m:=min_le_right (ρ i) (u i)
  have pos:=lt_min (pr i) (up i)
  dsimp only [h];constructor <;> linarith only [l,m,pos]
 let W(i:C):Set C:=V i∩(q i ⁻¹' Metric.ball (q i i) (h i))
 have wc(i:C):IsOpen (W i)∧i∈W i∧W i⊆V i:=by
  have tilt:Continuous (c30rTod5LiftArmScreen:Ω→E):=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
  have qc:ContinuousOn (q i) (V i):=tilt.comp_continuousOn ((θ i).continuousOn.mono (base i).2.2)
  exact ⟨qc.isOpen_inter_preimage (base i).1 Metric.isOpen_ball,⟨(base i).2.1,Metric.mem_ball_self (hp i)⟩,inter_subset_left⟩
 obtain ⟨N,cov⟩:=isCompact_univ.elim_finite_subcover W (fun i=>(wc i).1) (fun y _=>mem_iUnion.mpr ⟨y,(wc y).2.1⟩)
 let axis:Set E:={z:E|z 0=0∧z 1=0}
 have closed:IsClosed axis:=(isClosed_eq (axisRead 0).continuous continuous_const).inter (isClosed_eq (axisRead 1).continuous continuous_const)
 let K(i:C):Set E:=Metric.closedBall (q i i) (h i) ∩ axis
 have kc(i:C):IsCompact (K i):=(isCompact_closedBall _ _).inter_right closed
 have ku(i:C):K i⊆Metric.ball (q i i) (ρ i):=fun _ hy=>Metric.closedBall_subset_ball (low i).1 hy.1
 have zero(i:C):∀p∈K i,p 0=0∧p 1=0:=fun _ z=>z.2
 have thisK(i:C):
  ∃r>0,∃L≥0,∀p∈K i,∀z:E,‖z-p‖≤r→0<z 0→0<z 1→X i z∈H.outside∧
   ∀j:Fin 4,‖chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z‖≤L ∧
    ∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
     |chartB (restMassActualNativeSpacetimeTensorPull (X i) (B j)) z n t|≤L*‖z-p‖*‖n‖*‖t‖:=tab i (K i) (kc i) (ku i) (zero i)
 choose r rp Lp lp rules using thisK
 have common(Z:Finset C):∃δ>0,∀i∈Z,δ≤min (r i) (h i):=by
  induction Z using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | @insert j Z hj ih=>
   obtain ⟨δ,p,e⟩:=ih
   refine ⟨min δ (min (r j) (h j)),lt_min p (lt_min (rp j) (hp j)),?_⟩
   intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (e i hi)
 obtain ⟨δ,dpos,cd⟩:=common N
 let L:=∑i∈N,Lp i
 have lpos:0≤L:=Finset.sum_nonneg (fun i _=>lp i)
 refine ⟨W,N,δ,dpos,L,lpos,wc,?_,?_⟩
 · intro y
   obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (cov (mem_univ y))
   exact ⟨i,hi,hy⟩
 · intro i hi y hy q₀ z gap za zb zang
   have k:q₀∈K i:=⟨Metric.ball_subset_closedBall hy.2,by simp [axis,q₀,q,c30rTod5LiftArmScreen,eAxis]⟩
   have near:‖z-q₀‖≤r i:=gap.trans ((cd i hi).trans (min_le_left _ _))
   have dz:dist z q₀≤h i:=by rw [dist_eq_norm];exact gap.trans ((cd i hi).trans (min_le_right _ _))
   have room:z∈O i:=ball i (calc dist z (q i i)≤dist z q₀+dist q₀ (q i i):=dist_triangle _ _ _
       _<(h i)+(h i):=add_lt_add_of_le_of_lt dz (Metric.mem_ball.mp hy.2)
       _<u i:=(low i).2)
   have evt:=real i z room za zb
   rw [zang,(θ i).left_inv ((base i).2.2 hy.1)] at evt
   obtain ⟨out,law⟩:=rules i q₀ k z near za zb
   refine ⟨evt,out,?_⟩
   have ge:Lp i≤L:=Finset.single_le_sum (fun j _=>lp j) hi
   intro j
   refine ⟨(law j).1.trans ge,?_⟩
   intro n t n2 n3 t0 t1
   exact ((law j).2 n t n2 n3 t0 t1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ge (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))

/-- A single compact angular body, with its own original receiving patches, has
one finite cover/positive transverse width for all four measured forms. The two
positive normal coordinates are independent, and the actual physical event is
the original material event Y((A,B),y), not the signed continuation. -/
theorem c30rTod6_the_true_mixed_angular_body_has_one_finite_four_field_flux_cover_in_both_independent_positive_normal_radii
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)
 (Y:Ω×C→M)(κ η T a d:ℝ)(ep:0<η)(gt:1<a)(dp:0<d)(Φ:ℝ×C→C)
 (fc:Continuous Φ)(id₀:∀y,Φ (0,y)=y)
 (act:∀q∈truePositiveNormalSquare η,∀s:ℝ,
  (Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2)∈truePositiveNormalSquare η→∀y,
  Y ((Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2),Φ (s,y))=H.flow.eval s (Y (q,y)))
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,
  H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y))
 (original:OriginalFiniteTrueAllTimeRindlerAtlas H Y κ):
 ∃A:∀i:C,OriginalCountedPhysicalRindlerPatch H Y κ i,
 c30rTod6FiniteOriginalFluxAtlas H o Y (fun i=>(A i).θ) (fun i=>(A i).X) (fun i=>(A i).near):=by
 classical
 obtain ⟨A,_⟩:=original
 refine ⟨A,c30rTod6_compact_material_cover_assembles_actual_oriented_fluxes H o Y (fun i=>(A i).θ) (fun i=>(A i).X)
  (fun i=>(A i).near) (fun i=>(A i).O) (fun i=>⟨(A i).open_near,(A i).center,(A i).use⟩)
  (fun i=>(A i).in_chart ((A i).foot i (A i).center))
  (fun i z zo za zb=>((A i).positive_room z zo za zb).2.2.1) ?_⟩
 intro i
 exact c30rTod6_one_original_mixed_angular_room_controls_its_four_real_oriented_measurements_on_every_compact_portion_of_its_common_face H o Y κ η T a d ep gt dp Φ fc id₀ act i (A i) ret

/-- The ordinary branch has the same finite cover in the original global
Gaussian exponential J. In particular the returned event has the original
affine radius κAB/2 and original Killing time log(A)/κ. -/
theorem c30rTod6_the_same_ordinary_physical_Gaussian_end_has_a_finite_uniform_oriented_four_field_flux_cover
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}(o:ActualOrientationOn H.outside)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 let Y:Ω×↥c.val→M:=fun p=>J (κ*p.1.1*p.1.2/2) (Real.log p.1.1/κ,p.2)
 c30rTod6FiniteOriginalFluxAtlas H o Y (chartAt Ω) (actualArmSpacetimeRead J κ) (fun i=>(chartAt Ω i).source):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q J Y
 apply c30rTod6_compact_material_cover_assembles_actual_oriented_fluxes H o Y (chartAt Ω) (actualArmSpacetimeRead J κ)
   (fun i=>(chartAt Ω i).source) (fun _=>⊤)
 · exact fun i=>⟨(chartAt Ω i).open_source,mem_chart_source Ω i,Subset.rfl⟩
 · exact fun _=>Set.mem_univ _
 · intro i z _ _ _;rfl
 · exact c30rTod6_one_original_ordinary_positive_gravity_end_controls_all_four_physical_oriented_fluxes_over_every_compact_piece_of_each_of_its_signed_angular_rooms o R c up T tp D ch u V N κ kp model

/-- In the genuine positive part of a graph the two independent positive
null labels sum to a controlled multiple of its positive signed radial label,
including independent positive choices of units. -/
theorem c30rTod6_the_positive_radius_law_of_the_same_signed_graph_uses_its_own_two_original_null_rulers
 (μ ν r w:ℝ)(hm:0≤μ)(hn:0≤ν)(right:0≤r+w)(left:0≤r-w):
 |μ*(r+w)|+|ν*(r-w)|≤2*max μ ν*r:=by
 rw [abs_of_nonneg (mul_nonneg hm right),abs_of_nonneg (mul_nonneg hn left)]
 have a:=mul_le_mul_of_nonneg_right (le_max_left μ ν) right
 have b:=mul_le_mul_of_nonneg_right (le_max_right μ ν) left
 calc μ*(r+w)+ν*(r-w)≤max μ ν*(r+w)+max μ ν*(r-w):=add_le_add a b
      _=2*max μ ν*r:=by ring

/-- Compose the preceding scale with the exact, already audited, linear change
to the two native null coordinates of that same graph (no independent signed
extension is introduced). -/
theorem c30rTod6_the_same_positive_regular_graph_is_within_its_true_angular_foot_at_linear_radial_cost
 (μ ν:ℝ)(mp:0<μ)(np:0<ν)(z:E)
 (posA:0<c30rTod6PhysicalNullRelabel μ ν z 0)(posB:0<c30rTod6PhysicalNullRelabel μ ν z 1):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 ‖F z-c30rTod5LiftArmScreen (z 2,z 3)‖≤
 (max ‖eAxis 0‖ ‖eAxis 1‖)*(2*max μ ν*z 1):=by
 intro F
 have a:F z 0=μ*(z 1+z 0):=by simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;>ring
 have b:F z 1=ν*(z 1-z 0):=by simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;>ring
 have ang:(F z 2,F z 3)=(z 2,z 3):=by simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
 have ab:0<μ*(z 1+z 0):=by rw [←a];exact posA
 have bb:0<ν*(z 1-z 0):=by rw [←b];exact posB
 have suma:=c30rTod6_the_positive_radius_law_of_the_same_signed_graph_uses_its_own_two_original_null_rulers μ ν (z 1) (z 0) mp.le np.le
    ((mul_pos_iff_of_pos_left mp).mp ab).le ((mul_pos_iff_of_pos_left np).mp bb).le
 have prox:=c30rTod6_no_chamber_change_is_needed_to_read_the_original_two_normal_radii_in_the_compact_flux_bound (F z)
 rw [ang,a,b] at prox
 exact prox.trans (mul_le_mul_of_nonneg_left suma ((norm_nonneg _).trans (le_max_left _ _)))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_true_moving_columns_have_the_sum_of_the_reference_flux_and_the_two_measured_column_errors
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_mixed_angular_body_has_one_finite_four_field_flux_cover_in_both_independent_positive_normal_radii
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_ordinary_physical_Gaussian_end_has_a_finite_uniform_oriented_four_field_flux_cover
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_positive_regular_graph_is_within_its_true_angular_foot_at_linear_radial_cost

import C30RSeatEndsOriginalDoubleAxisCutHeight
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
def cutAxisOrder (Y:Type*)[NormedAddCommGroup Y][NormedSpace ℝ Y] :
    ((ℝ×Y)×ℝ)→L[ℝ]ℝ×ℝ×Y:=
  let x:=ContinuousLinearMap.fst ℝ (ℝ×Y) ℝ
  let a:=(ContinuousLinearMap.fst ℝ ℝ Y).comp x
  let b:=ContinuousLinearMap.snd ℝ (ℝ×Y) ℝ
  let y:=(ContinuousLinearMap.snd ℝ ℝ Y).comp x
  a.prod (b.prod y)

/-- On the original finite R20 section, in the *actual* unscaled transverse
two-normal exponential of any registered mark of this side, the defining
equation is B=b(A,y). The two original horizons give the opposite
normal readings: b_A>0 and the geometric boost-invariant radius AB has
strict positive derivative at every entered point, including either
positive open axis. This reads exactly the selected separated section
germ, not both exterior copies at their common ambient projection. -/
theorem the_actual_degree_one_section_at_its_registered_double_label_has_a_single_real_exponential_height_with_strictly_increasing_product_radius_on_the_selected_wedge
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val):
    let p:=l.val.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let Q:=A.room.actualAngularLipImmersion
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let C:=fun z:(ℝ×Y)×ℝ=>H.actualExpBase (Q z.1.2,chartBackward p (Q z.1.2) (z.1.1 • k true z.1.2+z.2 • k false z.1.2))
    C 0=p ∧ ∃(V:Set M)(side:V⊆H.outside)(b:ℝ×Y→ℝ),
      IsOpen V ∧ l.val.germ=𝓝[V] p ∧ b 0=0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ z in 𝓝 (0:(ℝ×Y)×ℝ),∀h:C z∈V,(⟨C z,side h⟩:H.outside)∈R.sectionSet ↔ z.2=b z.1) ∧
      ∀ᶠ v in 𝓝 (0:ℝ×Y),DifferentiableAt ℝ b v ∧ 0<fderiv ℝ b v (1,0) ∧
        (0≤v.1→0≤b v→(0<v.1 ∨ 0<b v)→0<fderiv ℝ (fun x:ℝ×Y=>x.1*b x) v (1,0)):=by
  classical
  intro p e Y Q k C
  let E:=ℝ×ℝ×Y
  let Z:=fun w:E=>Q w.2.2
  let vc:=fun w:E=>chartBackward p (Z w) (w.1 • ((1:ℝ) • k true w.2.2)+w.2.1 • ((1:ℝ) • k false w.2.2))
  let J:=fun w:E=>H.actualExpBase (Z w,vc w)
  let j:=e∘J;let L:=cutAxisOrder Y
  have old(z:(ℝ×Y)×ℝ):C z=J (L z):=by
    change H.actualExpBase (Q z.1.2,chartBackward p (Q z.1.2) (z.1.1 • k true z.1.2+z.2 • k false z.1.2))=H.actualExpBase (Q z.1.2,chartBackward p (Q z.1.2) (z.1.1 • ((1:ℝ) • k true z.1.2)+z.2 • ((1:ℝ) • k false z.1.2)))
    simp only [one_smul]
  have Q0:Q 0=p:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
  have frame:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood.self_of_nhds
  obtain ⟨baseline,js,rows,inside,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  have J0:J 0=p:=baseline.trans Q0
  have Es:ContDiffAt ℝ ∞ j 0:=js
  have j0:j 0=e p:=congrArg e J0
  have c0:C 0=p:=(old 0).trans ((congrArg J L.map_zero).trans J0)
  refine ⟨c0,?_⟩
  obtain ⟨_,_,_,faces⟩:=R.mixed
  obtain ⟨t,y,nat,V,U,op,vD,mark,uo,up,_,read,_⟩:=faces l
  let K:Set M:={x|nat.rho x=0}
  obtain ⟨θ,zero,sm,_,_,ker,real⟩:=A.room.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes A.orientation K nat.rho nat.rho_smooth nat.rho_zero (Eventually.of_forall fun _=>Iff.rfl) nat.tangent_positive
  let W:=j∘(L:((ℝ×Y)×ℝ)→E)
  let F:=θ∘W
  have w0:W 0=e p:=(congrArg j L.map_zero).trans j0
  have ws:ContDiffAt ℝ ∞ W 0:=(show ContDiffAt ℝ ∞ j (L 0) from L.map_zero.symm ▸ Es).comp _ L.contDiff.contDiffAt
  have Fs:ContDiffAt ℝ ∞ F 0:=(show ContDiffAt ℝ ∞ θ (W 0) from w0.symm ▸ sm).comp _ ws
  have F0:F 0=0:=by change θ (W 0)=0;rw [w0];exact zero
  let Kp:=k true 0;let Km:=k false 0
  let g:=chartB (coordTensor H.g p) (e p)
  have pair:0<g Kp Km:=by
    change 0<chartB (coordTensor H.g p) (e p) _ _;rw [←show e (Q 0)=e p from congrArg e Q0];exact frame.2.2.2.1
  have nl(i:Bool):g (k i 0) (k i 0)=0:=by
    change chartB (coordTensor H.g p) (e p) _ _=0;rw [←show e (Q 0)=e p from congrArg e Q0];exact (frame.2.2.1 i).2.1
  have neg:=the_two_opposite_paired_true_outward_corner_nulls_have_opposite_strict_readings_against_every_defining_function_with_spacelike_kernel g Kp Km (fderiv ℝ θ (e p)) (chartB_symm H.g H.lorentz p (e p)) (nl true) (nl false) pair ker
  have chain(z:(ℝ×Y)×ℝ):fderiv ℝ F 0 z=fderiv ℝ θ (e p) (fderiv ℝ j 0 (L z)):=by
    change fderiv ℝ (θ∘W) 0 z=_
    rw [fderiv_comp _ (w0.symm ▸ sm.differentiableAt (by simp)) (ws.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,w0]
    change fderiv ℝ θ (e p) (fderiv ℝ (j∘(L:((ℝ×Y)×ℝ)→E)) 0 z)=_
    rw [fderiv_comp _ (L.map_zero.symm ▸ Es.differentiableAt (by simp)) L.differentiableAt,L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,L.map_zero]
  have row(z:E):fderiv ℝ j 0 z=z.1 • k true 0+z.2.1 • k false 0+fderiv ℝ (e∘Q) 0 z.2.2:=by
    have hh:=rows z
    change fderiv ℝ j (0,0,(0:Y)) z=z.1 • ((1:ℝ) • k true 0)+z.2.1 • ((1:ℝ) • k false 0)+fderiv ℝ (e∘Q) 0 z.2.2 at hh
    rw [one_smul,one_smul] at hh
    exact hh
  have a:fderiv ℝ j 0 (L ((1,0),0))=Kp:=by rw [row];change (1:ℝ) • Kp+ (0:ℝ) • Km + fderiv ℝ (e∘Q) 0 0=Kp;simp
  have b₀:fderiv ℝ j 0 (L (0,1))=Km:=by rw [row];change (0:ℝ) • Kp+ (1:ℝ) • Km + fderiv ℝ (e∘Q) 0 0=Km;simp
  have opSigns:fderiv ℝ F 0 ((1,0),0)*fderiv ℝ F 0 (0,1)<0:=by rw [chain,chain,a,b₀];exact neg
  obtain ⟨b,bz,bs,graph,slope⟩:=opposite_normal_readings_of_the_same_real_corner_zero_equation_produce_its_positive_graph_slope_and_strict_inward_product_radius F 0 Fs F0 opSigns
  refine ⟨V,vD,b,op,mark,bz,bs,?_,slope⟩
  have en:Tendsto W (𝓝 0) (𝓝 (e p)):=w0 ▸ ws.continuousAt.tendsto
  have ln:Tendsto L (𝓝 0) (𝓝 0):=L.map_zero ▸ L.continuous.tendsto 0
  have native:∀ᶠ z:(ℝ×Y)×ℝ in 𝓝 0,e.symm (W z)=C z:=by
    filter_upwards [ln.eventually inside] with z hz;rw [old];exact e.left_inv hz.2
  have target:e p∈e.target:=e.map_source (mem_extChartAt_source p)
  have eb:Tendsto e.symm (𝓝 (e p)) (𝓝 p):=by
    have S:ContinuousAt e.symm (e p):=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds target) |>.continuousAt
    simpa only [e.left_inv (mem_extChartAt_source p)] using S.tendsto
  have cn:Tendsto C (𝓝 0) (𝓝 p):=(tendsto_congr' native).mp (eb.comp en)
  filter_upwards [en.eventually real,cn.eventually (uo.mem_nhds up),native,graph] with z re uz ne ra
  intro h
  exact (read ⟨C z,vD h⟩ ⟨uz,h⟩).trans ((show θ (W z)=0↔nat.rho (C z)=0 from ne ▸ re).symm.trans ra)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degree_one_section_at_its_registered_double_label_has_a_single_real_exponential_height_with_strictly_increasing_product_radius_on_the_selected_wedge

import C30RSeatEndsOneTrueStationaryTranslationOfASignedPhysicalGaussianRoomCarriesItsFullRankAndAllComponentsOfTheOriginalMetricAndMaxwellTensorR3
import C30RSeatEndsTheSameOriginalGaussianExponentialOfTheLogarithmicallyReachedPhysicalHorizonHasItsOwnNonsingularSignedRoomAndTheExactConstantSurfaceGravityRowR3
import C30RSeatEndsAffinePeriodDomain
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section

/-- Compactness is used on the actual reference interval of TIMES, not
on the entire patch of angles. Integer iteration is applied to the
literal truth value at fixed radius and angle, so it preserves both. -/
theorem a_real_periodic_property_holding_in_an_open_room_at_every_point_of_the_fundamental_axis_holds_on_one_fixed_open_transverse_room_for_all_real_times
    {Y:Type*}[TopologicalSpace Y](T:ℝ)(tp:0<T)(y:Y)(U:Set Y)(uo:IsOpen U)(uy:y∈U)(Good:Set (ℝ×Y))
    (start:∀t∈Icc (0:ℝ) T,(t,y)∈interior Good)
    (per:∀b∈U,∀t:ℝ,((t+T,b)∈Good ↔ (t,b)∈Good)):
    ∃D:Set Y,IsOpen D ∧ y∈D ∧ D⊆U ∧ ∀b∈D,∀t:ℝ,(t,b)∈Good:=by
  have init:(Icc (0:ℝ) T)×ˢ({y}:Set Y)⊆interior Good:=by
    rintro ⟨t,b⟩ ⟨ht,hb⟩;have e:b=y:=hb;subst b;exact start t ht
  obtain ⟨A,B,_,bo,ca,cb,box⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior init
  refine ⟨B∩U,bo.inter uo,⟨cb (mem_singleton y),uy⟩,inter_subset_right,?_⟩
  rintro b ⟨hb,bu⟩ t
  let p:=fun s:ℝ=>(s,b)∈Good
  have pp:Function.Periodic p T:=fun s=>propext (per _ bu s)
  have found:p t∈range p:=mem_range_self _
  rw [←pp.image_Icc tp 0] at found
  obtain ⟨s,hs,e⟩:=found
  have h0:p s:=interior_subset (box ⟨ca (by simpa using hs),hb⟩)
  exact e.mp h0

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem the_true_open_four_coordinate_inverse_controls_the_rank_of_the_original_spacetime_map
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](X:E→M)(x:E)(p:M)
    (src:X x∈(extChartAt STModel p).source)(sm:ContMDiffAt 𝓘(ℝ,E) STModel ∞ X x)
    (B:E≃L[ℝ]SpaceTimeModel)(hB:HasFDerivAt ((extChartAt STModel p)∘X) (B:E→L[ℝ]SpaceTimeModel) x):
    PhysicalRegularAt X x:=by
  have written:ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (X x):=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using src)
  have eq:=mfderiv_comp x (written.mdifferentiableAt (by decide)) (sm.mdifferentiableAt (by decide))
  rw [mfderiv_eq_fderiv,hB.fderiv] at eq
  refine ⟨sm,?_⟩
  intro u v h;apply B.injective
  exact (DFunLike.congr_fun eq u).trans ((congrArg (mfderiv STModel STModel (extChartAt STModel p) (X x)) h).trans (DFunLike.congr_fun eq v).symm)

/-- The same open angular chart works at *every* time. Its radial width
is not the infimum of unrelated widths over the real line. The full
physical g and F in its four retained source directions are exactly
periodic, not just periodic at the zero sheet or up to any finite order. -/
theorem the_signed_rooms_of_one_period_of_a_genuine_logarithmic_Gaussian_half_give_a_smaller_actual_four_dimensional_source_at_all_real_times_with_the_original_g_and_F_literally_periodic
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T s:ℝ)(tp:0<T)
    (rooms:∀t y,ActualRegularLogGaussianPrice H V J κ t y)
    (move:∀D:Set C,IsCompact D→∃ε>0,∀r∈Ioo (-ε) ε,∀t:ℝ,∀b∈D,J r (t+T,b)=H.flow.eval s (J r (t,b))):
    ∀y:C,let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ))
      let X:=fun v:E=>J v.1 (v.2.1,e.symm v.2.2)
      ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃η>0,
        ∀r∈Ioo (-η) η,∀b∈O,∀t:ℝ,
          PhysicalRegularAt X (r,t,b) ∧ X (r,t+T,b)=H.flow.eval s (X (r,t,b)) ∧
          ∀u v:E,PhysicalPullbackAt H.g X (r,t+T,b) u v=PhysicalPullbackAt H.g X (r,t,b) u v ∧
                   PhysicalPullbackAt H.F X (r,t+T,b) u v=PhysicalPullbackAt H.F X (r,t,b) u v:=by
  classical
  intro y e E X
  letI :LocallyCompactSpace C:=ChartedSpace.locallyCompactSpace (H:=ℝ×ℝ) C
  obtain ⟨K,kc,ky⟩:=exists_compact_mem_nhds y
  obtain ⟨δ,dp,mv⟩:=move K kc
  let q:=e y
  let c:ℝ×(ℝ×ℝ):=(0,q)
  let v:=fun (t:ℝ)(b:ℝ×(ℝ×ℝ))=>(b.1,t,b.2)
  let b:=fun z:E=>(z.1,z.2.2)
  let d:E:=(0,T,0)
  have ey:y∈e.source:=mem_chart_source _ _
  have eqy:e.symm q=y:=e.left_inv ey
  have rq:q∈e.target:=e.map_source ey
  have nK: e.symm ⁻¹' K ∈𝓝 q:= (e.symm.continuousAt rq).preimage_mem_nhds (eqy.symm ▸ ky)
  obtain ⟨W,Wsub,wo,wq⟩:=_root_.mem_nhds_iff.mp (inter_mem nK (e.open_target.mem_nhds rq))
  let domain:=Ioo (-δ) δ ×ˢ W
  have od:IsOpen domain:=isOpen_Ioo.prod wo
  have cq:c∈domain:=⟨⟨neg_lt_zero.mpr dp,dp⟩,wq⟩
  have trans(t:ℝ)(b₀:ℝ×(ℝ×ℝ)):v t b₀+d=v (t+T) b₀:=by
    change (b₀.1+0,t+T,b₀.2+0)=(b₀.1,t+T,b₀.2);simp
  have bcon:Continuous b:=continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have shifts(t:ℝ)(b₀:ℝ×(ℝ×ℝ))(hc:b₀∈domain):∀ᶠ z in 𝓝 (v t b₀),X (z+d)=H.flow.eval s (X z):=by
    have near:b ⁻¹' domain∈𝓝 (v t b₀):=bcon.continuousAt.preimage_mem_nhds (od.mem_nhds hc)
    filter_upwards [near] with z hz
    have hz':z.1∈Ioo (-δ) δ ∧ z.2.2∈W:=hz
    have same:z+d=(z.1,z.2.1+T,z.2.2):=by change (z.1+0,z.2.1+T,z.2.2+0)=_;simp
    rw [same];exact mv z.1 hz'.1 z.2.1 (e.symm z.2.2) (Wsub hz'.2).1
  let Good:Set (ℝ×(ℝ×(ℝ×ℝ))):={z|PhysicalRegularAt X (v z.1 z.2)}
  have sw:Continuous (fun z:ℝ×(ℝ×(ℝ×ℝ))=>v z.1 z.2):=
    (continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have start(t:ℝ): (t,c)∈interior Good:=by
    let x:=v t c;let p:=V (t,e.symm q)
    obtain ⟨B,O,op,owned,_,_,reg⟩:=(rooms t y).1
    apply mem_interior_iff_mem_nhds.mpr
    have nb : {z:ℝ×(ℝ×(ℝ×ℝ)) | v z.1 z.2∈O} ∈ 𝓝 (t,c) :=
      (sw.tendsto (t,c)).eventually (op.mem_nhds (show v t c ∈ O from owned))
    filter_upwards [nb] with z hz
    obtain ⟨sc,smooth,_,_,⟨B₀,hB⟩,_⟩:=reg (v z.1 z.2) hz
    exact the_true_open_four_coordinate_inverse_controls_the_rank_of_the_original_spacetime_map X (v z.1 z.2) p sc smooth B₀ hB
  have per(z)(hz:z∈domain)(t:ℝ):((t+T,z)∈Good ↔ (t,z)∈Good):=by
    have h:=a_physical_written_period_preserves_smooth_full_rank_in_both_directions_and_at_each_regular_point_preserves_the_genuine_metric_and_Maxwell_rows H X d s (v t z) (shifts t z hz)
    rw [trans] at h
    exact h.1
  obtain ⟨D₀,Dopen,cy,sub,whole⟩:=a_real_periodic_property_holding_in_an_open_room_at_every_point_of_the_fundamental_axis_holds_on_one_fixed_open_transverse_room_for_all_real_times T tp c domain od cq Good (fun t _=>start t) per
  obtain ⟨R,hR,S₀,hS,box⟩:=mem_nhds_prod_iff.mp (Dopen.mem_nhds cy)
  obtain ⟨η,ep,rad⟩:=Metric.mem_nhds_iff.mp hR
  obtain ⟨O,os,oo,oq⟩:=_root_.mem_nhds_iff.mp hS
  have zeroS:((0:ℝ),q)∈R×ˢS₀:=⟨mem_of_mem_nhds hR,mem_of_mem_nhds hS⟩
  refine ⟨O,oo,oq,fun z hz => (Wsub ((sub (box (show ((0:ℝ),z)∈R×ˢS₀ from ⟨zeroS.1,os hz⟩))).2)).2,η,ep,?_⟩
  intro r hr z hz t
  have rR:r∈R:=rad (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];exact hr)
  have zz:(r,z)∈D₀:=box ⟨rR,os hz⟩
  have good:PhysicalRegularAt X (v t (r,z)):=whole _ zz t
  have sh:=shifts t (r,z) (sub zz)
  have rs:=a_physical_written_period_preserves_smooth_full_rank_in_both_directions_and_at_each_regular_point_preserves_the_genuine_metric_and_Maxwell_rows H X d s (v t (r,z)) sh
  have point:=sh.self_of_nhds
  rw [trans] at rs point
  exact ⟨good,point,rs.2 good⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_rooms_of_one_period_of_a_genuine_logarithmic_Gaussian_half_give_a_smaller_actual_four_dimensional_source_at_all_real_times_with_the_original_g_and_F_literally_periodic

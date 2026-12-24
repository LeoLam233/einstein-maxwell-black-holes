import C30RSeatEndsTwoOriginalSignedChartRoomsOfTheSameCompletedPhysicalArmIdentifyTheirGenuineSimultaneousNormalExponentialFlightsByOnlyTheOriginalAngularRelabellingR2
import C30RSeatEndsThePhysicallyRegisteredOldAndCompletedTwoAxisChartsShareTheirActualJointNormalFlightOnTheWholePositiveWedgeR2
open Set Filter Metric Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput Tod4 Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel

private theorem normalSmoothOnOneDomain {G:Cov2}{O:Set E}{p:E}
    (op:IsOpen O)(po:p∈O)(spray:ContDiffOn ℝ ∞ (geodesicField G) ((Prod.fst:GeodesicState→E) ⁻¹' O))
    (A:ActualChartIVP G O p):
    ∃W:Set GeodesicState,IsOpen W ∧ (p,0)∈W ∧ W⊆A.domain ∧ ContDiffOn ℝ ∞ A.exp W:=by
  have reg:RegularSpray G O:=fun _ hx=>(spray.contDiffAt ((op.preimage continuous_fst).mem_nhds hx)).of_le (by simp)
  obtain ⟨B,sm⟩:=actualChartIVP_smooth_for_original_affine_metric G O op p po spray
  let W:=A.domain∩B.domain
  refine ⟨W,A.domain_open.inter B.domain_open,⟨A.domain_mem,B.domain_mem⟩,inter_subset_left,?_⟩
  have bs:ContDiffOn ℝ ∞ B.exp W:=fun u hu=>(B.actual_exp_contDiffAt_infty sm hu.2).contDiffWithinAt
  apply bs.congr
  intro u ⟨ua,ub⟩
  have tr:TrueGeodesicArc G O (A.unitArc u) (Icc (0:ℝ) 1):=fun t ht=>
    A.unitArc_true ua t ⟨(by norm_num:(-1:ℝ)≤0).trans ht.1,ht.2⟩
  have endB:=actual_short_exponential_reads_any_same_physical_unit_arc B reg u ub (A.unitArc u) tr (A.unitArc_zero u)
  exact (A.unitArc_one ua).symm.trans endB.symm

/-- The extension is read as an original spacetime map only at strictly
positive normals. Off the positive quadrant, only its genuine smooth
coordinate exponential is used: this also covers a physically missing foot. -/
theorem the_signed_completed_angular_room_of_the_registered_arm_itself_owns_one_smooth_full_rank_simultaneous_normal_flight_and_its_whole_positive_quadrant_lies_in_the_original_spacetime
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S](H:ClassificationInput (M:=M) (S:=S))
    (κ T:ℝ)(G F:Cov2)(O:Set E)(oo:IsOpen O)(p:E)(po:p∈O)(pa:p 0=0)(pb:p 1=0)(I:E→M)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)(det:∀z∈O,(G z).det<0)
    (form:ActualRegisteredNormalFormOfTheCompletedArm κ T G O)
    (phys:∀z∈O,0<z 0→0<z 1→PhysicalRegularAt I z ∧ I z∈H.outside ∧
     G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull I H.F z):
    ∃A:ActualChartIVP G O p,∃e:OpenPartialHomeomorph E E,∃W:Set E,
      IsOpen W ∧ p∈W ∧ W⊆e.source ∧ (∀x,e x=A.exp (actualCornerFootPart x,actualCornerTwoNormalPart x)) ∧ e p=p ∧
      ContDiffOn ℝ ∞ e W ∧ ∀x∈W,(actualCornerFootPart x,actualCornerTwoNormalPart x)∈A.domain ∧
        ((0<(e x) 0 ∧ 0<(e x) 1)↔(0<x 0 ∧ 0<x 1)) ∧
        (0<x 0→0<x 1→PhysicalRegularAt (I∘e) x ∧ (I∘e) x∈H.outside ∧
         G (e x)=restMassActualNativeSpacetimeTensorPull I H.g (e x) ∧ F (e x)=restMassActualNativeSpacetimeTensorPull I H.F (e x) ∧
         ∀t∈Ioc (0:ℝ) 1, let z:=(A.unitArc (actualCornerFootPart x,actualCornerTwoNormalPart x) t).1
           z∈O ∧ 0<z 0 ∧ 0<z 1 ∧ I z∈H.outside):=by
  obtain ⟨f,h,γ,idg,fs,hs,sy⟩:=form
  subst G
  let G:=gncActualCompletedMetricMatrix κ T f h γ
  have spray:=horizon_written_spray_contDiffOn G oo gs (fun z hz=>(det z hz).ne)
  obtain ⟨A,e,write,ep,src,_,_,near⟩:=the_actual_normal_exponential_keeps_both_full_quadrants_and_the_entire_positive_radius_of_the_same_true_geodesic κ T f h γ O oo p po pa pb
    (fun z hz=>(fs.contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp))
    (fun j z hz=>((hs j).contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp)) spray
  obtain ⟨W,wo,wp,_,smooth⟩:=normalSmoothOnOneDomain oo po spray A
  let N:=actualCornerTwoNormalPart;let B:=actualCornerFootPart;let L:E→L[ℝ]GeodesicState:=B.prod N
  have np:N p=0:=by change p 0 • eAxis 0+p 1 • eAxis 1=0;rw [pa,pb,zero_smul,zero_smul,zero_add]
  have bp:B p=p:=by change p-N p=p;rw [np,sub_zero]
  have lp:L p=(p,0):=Prod.ext bp np
  let V:=L ⁻¹' W
  have vo:IsOpen V:=wo.preimage L.continuous
  have vp:p∈V:=by change L p∈W;rw [lp];exact wp
  have es:ContDiffOn ℝ ∞ e V:=by
    have ce:ContDiffOn ℝ ∞ (A.exp ∘ L) V:=smooth.comp L.contDiff.contDiffOn (fun _ hx=>hx)
    exact ce.congr (fun x _=>write x)
  have idd:HasFDerivAt (e:E→E) (ContinuousLinearMap.id ℝ E) p:=by
    have da:HasFDerivAt A.exp ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (L p):=lp.symm ▸ A.exp_deriv_rest
    have id:((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp L=ContinuousLinearMap.id ℝ E:=by
      ext z : 1;change (z-N z)+N z=z;exact sub_add_cancel _ _
    have eq:(e:E→E)=A.exp ∘ L:=funext write
    rw [eq,←id]
    exact da.comp p L.hasFDerivAt
  have dc:ContinuousAt (fderiv ℝ (e:E→E)) p:=(es.contDiffAt (vo.mem_nhds vp)).continuousAt_fderiv (by simp)
  have jd:∀ᶠ x in 𝓝 p,‖fderiv ℝ (e:E→E) x-ContinuousLinearMap.id ℝ E‖<1:=by
    have hh:=dc.eventually (Metric.ball_mem_nhds (fderiv ℝ (e:E→E) p) (by norm_num:(0:ℝ)<1))
    simpa only [Metric.mem_ball,dist_eq_norm,idd.fderiv] using hh
  have vx:∀ᶠ x in 𝓝 p,x∈V:=vo.mem_nhds vp
  have ex:∀ᶠ x in 𝓝 p,x∈e.source:=e.open_source.mem_nhds src
  have ox:∀ᶠ x in 𝓝 p,e x∈O:=(e.continuousAt src) (ep.symm ▸ oo.mem_nhds po)
  have valid:=near.and (vx.and (ex.and (jd.and ox)))
  obtain ⟨U,us,uo,up⟩:=_root_.mem_nhds_iff.mp valid
  refine ⟨A,e,U,uo,up,fun x hx=>(us hx).2.2.1,write,ep,es.mono (fun x hx=>(us hx).2.1),?_⟩
  intro x hx
  obtain ⟨n,xv,_,bound,inside⟩:=us hx
  refine ⟨n.1,n.2.2.1,?_⟩
  intro xa xb
  obtain ⟨a,b⟩:=n.2.2.1.mpr ⟨xa,xb⟩
  obtain ⟨reg,doc,gm,fm⟩:=phys (e x) inside a b
  have ed:ContMDiffAt STModel STModel ∞ (e:E→E) x:=contMDiffAt_iff_contDiffAt.mpr (es.contDiffAt (vo.mem_nhds xv))
  have inj:Injective (fderiv ℝ (e:E→E) x):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra ne
    have pos:=norm_pos_iff.mpr ne
    have h:‖(fderiv ℝ (e:E→E) x-ContinuousLinearMap.id ℝ E) z‖≤‖fderiv ℝ (e:E→E) x-ContinuousLinearMap.id ℝ E‖*‖z‖:=
      (fderiv ℝ (e:E→E) x-ContinuousLinearMap.id ℝ E).le_opNorm z
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,hz,zero_sub,norm_neg] at h
    exact (not_lt_of_ge h) (by simpa only [one_mul] using mul_lt_mul_of_pos_right bound pos)
  have em:Injective (mfderiv STModel STModel (e:E→E) x):=by
    have eq : (mfderiv STModel STModel (e:E→E) x : E→L[ℝ]E)=fderiv ℝ (e:E→E) x:=mfderiv_eq_fderiv
    intro u v huv
    apply inj
    exact (congrArg (fun L:E→L[ℝ]E=>L u) eq).symm.trans (huv.trans (congrArg (fun L:E→L[ℝ]E=>L v) eq))
  have rank:PhysicalRegularAt (I∘e) x:=by
    refine ⟨reg.1.comp x ed,?_⟩
    rw [mfderiv_comp x (reg.1.mdifferentiableAt (by decide)) (ed.mdifferentiableAt (by decide))]
    exact reg.2.comp em
  exact ⟨rank,doc,gm,fm,fun t ht=>by
    obtain ⟨hz,h₀,h₁⟩:=n.2.2.2.2 xa xb t ht
    exact ⟨hz,h₀,h₁,(phys _ hz h₀ h₁).2.1⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_completed_angular_room_of_the_registered_arm_itself_owns_one_smooth_full_rank_simultaneous_normal_flight_and_its_whole_positive_quadrant_lies_in_the_original_spacetime

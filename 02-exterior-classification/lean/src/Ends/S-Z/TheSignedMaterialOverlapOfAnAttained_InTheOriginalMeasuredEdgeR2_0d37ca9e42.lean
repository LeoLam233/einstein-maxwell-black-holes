import C30RSeatEndsThePhysicalCutReaderAndTheRegisteredDoubleOriginGiveActualReciprocalSmoothChangesToTheMaterialAngleInsideTheChosenCountingAtlasOnTheirOriginalLociR2
import C30RSeatEndsTheOriginalSignedMaterialChartsOfTheMixedArmGiveTheTrueSmoothAngularReaderAndWriterOfTheSamePhysicalZeroSectionOnItsActualOverlapR3
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M][T2Space M]
local notation "Ω" => RealAnglePlane
local notation "A₂" => 𝓘(ℝ,RealAnglePlane)
variable {C E:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold A₂ ∞ C]
 [TopologicalSpace E][ChartedSpace Ω E][IsManifold A₂ ∞ E]

/-- The actual two-axis writer is used on every nearby old angle, not
just at one point. Its zero plane reads the real bifurcation event. -/
theorem a_signed_original_material_overlap_at_each_angle_of_an_actual_open_arm_gives_the_original_smooth_screen_and_an_ambient_inverse_reader_of_its_registered_origin
 (J:ℝ→ℝ×C→M)(κ:ℝ)(q:C→M)(each:∀y,ActualPhysicalOverlapOfTheSameCompletedWedge J κ y (q y))(x:C):
 witnessedPhysicalAngularReader q x:=by
 classical
 let V:Set C:=univ
 let ι:C→V:=fun v=>⟨v,mem_univ _⟩
 let e:=chartAt Ω x
 have ict:Continuous ι:=continuous_id.subtype_mk _
 obtain ⟨j,owned⟩:=each x
 obtain ⟨read,ctr,wr,rd,left,near⟩:=a_registered_completed_two_axis_chart_has_its_actual_smooth_angular_writer_and_ambient_reader_for_the_same_whole_germ_of_original_corner_points
    J κ V (fun v:V=>q v.val) (fun v=>each v.val) (ι x) j owned
 let W:=fun v:Ω=>j (0,0,v)
 have h:∀ᶠ v in 𝓝 x,W (e v)=q v ∧ read (q v)=e v:=(ict.tendsto x).eventually near
 have ec:ContMDiffAt A₂ A₂ ∞ e x:=(contMDiffOn_chart (I:=A₂) (x:=x)).contMDiffAt (e.open_source.mem_nhds (mem_chart_source _ _))
 have wc:ContMDiffAt A₂ STModel ∞ W (e x):=wr
 exact ⟨(wc.comp x ec).congr_of_eventuallyEq (h.mono (fun _ g=>g.1.symm)),read,rd,h.mono (fun _ g=>g.2)⟩

/-- A witnessed physical angular inverse is intrinsic under the genuine
open, locally bi-smooth angular transition. No derivative or extension
of the new screen is assumed. -/
theorem a_witnessed_material_origin_on_an_actual_open_arm_has_its_own_smooth_ambient_inverse_in_the_bismoothed_measured_edge
 (e:OpenPartialHomeomorph C E)(x:C)(hx:x∈e.source)
 (fw:ContMDiffAt A₂ A₂ ∞ e x)(bw:ContMDiffAt A₂ A₂ ∞ e.symm (e x))
 (p:C→M)(q:E→M)(own:witnessedPhysicalAngularReader p x)(same:q∘e=ᶠ[𝓝 x] p):
 witnessedPhysicalAngularReader q (e x):=by
 classical
 let c:=chartAt Ω x
 let d:=chartAt Ω (e x)
 have en:e x∈e.target:=e.map_source hx
 have ex:e.symm (e x)=x:=e.left_inv hx
 have t:Tendsto e.symm (𝓝 (e x)) (𝓝 x):=by simpa only [ex] using (e.symm.continuousAt en).tendsto
 have qpre:q=ᶠ[𝓝 (e x)] p∘e.symm:=by
   filter_upwards [t.eventually same,e.open_target.eventually_mem en] with u h hu
   change q (e (e.symm u))=p (e.symm u) at h
   rwa [e.right_inv hu] at h
 obtain ⟨pc,r,rreg,rr⟩:=own
 have q0:q (e x)=p x:=same.self_of_nhds
 have qc:ContMDiffAt A₂ STModel ∞ q (e x):=(((ex.symm) ▸ pc).comp (e x) bw).congr_of_eventuallyEq qpre
 let rd:M→Ω:=fun m=>d (e (c.symm (r m)))
 have cx:x∈c.source:=mem_chart_source _ _
 have dx:e x∈d.source:=mem_chart_source _ _
 have h₀:r (q (e x))=c x:=by rw [q0];exact rr.self_of_nhds
 have rs:ContMDiffAt STModel A₂ ∞ r (q (e x)):=q0.symm ▸ rreg
 have cc:ContMDiffAt A₂ A₂ ∞ c.symm (c x):=(contMDiffOn_chart_symm (I:=A₂) (x:=x)).contMDiffAt (c.open_target.mem_nhds (c.map_source cx))
 have put:c.symm (r (q (e x)))=x:=by rw [h₀,c.left_inv cx]
 have rs2:= (h₀.symm ▸ cc).comp (q (e x)) rs
 have rs3:= (put.symm ▸ fw).comp (q (e x)) rs2
 have ds:ContMDiffAt A₂ A₂ ∞ d (e x):=(contMDiffOn_chart (I:=A₂) (x:=e x)).contMDiffAt (d.open_source.mem_nhds dx)
 have atE:(e ∘ (c.symm ∘ r)) (q (e x))=e x:=congrArg e put
 refine ⟨qc,rd,(atE.symm ▸ ds).comp (q (e x)) rs3,?_⟩
 filter_upwards [qpre,t.eventually rr,t.eventually (c.open_source.mem_nhds cx),e.open_target.eventually_mem en] with u hu hr hc he
 change d (e (c.symm (r (q u))))=d u
 change q u=p (e.symm u) at hu
 rw [hu,hr,c.left_inv hc,e.right_inv he]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_signed_original_material_overlap_at_each_angle_of_an_actual_open_arm_gives_the_original_smooth_screen_and_an_ambient_inverse_reader_of_its_registered_origin
#print axioms EMClassification.C30RSeatEnds.a_witnessed_material_origin_on_an_actual_open_arm_has_its_own_smooth_ambient_inverse_in_the_bismoothed_measured_edge

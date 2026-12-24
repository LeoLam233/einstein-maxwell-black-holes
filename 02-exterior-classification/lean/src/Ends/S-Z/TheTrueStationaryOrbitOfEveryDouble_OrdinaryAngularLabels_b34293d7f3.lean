import C30RSeatEndsThePhysicalCutReaderAndTheRegisteredDoubleOriginGiveActualReciprocalSmoothChangesToTheMaterialAngleInsideTheChosenCountingAtlasOnTheirOriginalLociR2
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane
local notation "A₂" => 𝓘(ℝ,RealAnglePlane)

/-- Even if the cut event at y is ordinary, its attained material origin
is read in the identical measured angle whenever the true angular orbit
visits a bifurcation label. Both directions are actual old flows. -/
theorem the_real_stationary_angular_orbit_of_an_actual_double_mark_transports_its_native_origin_reader_to_every_angle_of_the_orbit_in_the_same_open_material_registry
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(ui:∀t z,P t z∈U↔z∈U)
 (carry:∀v:U,∀t,∀z:U,z.val=P t v.val→b z=H.originalDoubleKillingLabel t (b v))
 [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold A₂ ∞ (edgeOf R.sectionSet)]
 (smooth:∀t,ContMDiff A₂ A₂ ∞ (P t))
 (q:edgeOf R.sectionSet→M)(read:∀z:U,q z.val=(b z).val.point)
 (doubleReader:∀z∈doubleEdgeOf R,witnessedPhysicalAngularReader q z)
 (y:U)(s:ℝ)(hit:P s y.val∈doubleEdgeOf R):witnessedPhysicalAngularReader q y.val:=by
 classical
 let x:=P s y.val
 have back(v:edgeOf R.sectionSet):P (-s) (P s v)=v:=by rw [←dyn.add,neg_add_cancel,dyn.zero]
 have fback(p:M):H.flow.eval (-s) (H.flow.eval s p)=p:=by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
 have fs(t:ℝ):ContMDiff STModel STModel ∞ (H.flow.eval t):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have equiv(z:U):q (P s z.val)=H.flow.eval s (q z.val):=by
   let z':U:=⟨P s z.val,(ui s z.val).mpr z.property⟩
   have eq:=(carry z s z' rfl)
   calc
    _= (b z').val.point:=read z'
    _= (H.originalDoubleKillingLabel s (b z)).val.point:=congrArg (fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point) eq
    _= H.flow.eval s (q z.val):=by rw [read];rfl
 obtain ⟨atx,r,rs,rx⟩:=doubleReader x hit
 have tx:Tendsto (P s) (𝓝 y.val) (𝓝 x):=(smooth s).continuous.continuousAt.tendsto
 have eq0:q x=H.flow.eval s (q y.val):=equiv y
 have qt:ContMDiffAt A₂ STModel ∞ (q ∘ P s) y.val:=atx.comp y.val (smooth s).contMDiffAt
 have own:ContMDiffAt A₂ STModel ∞ q y.val:=by
   apply ((fs (-s)).contMDiffAt.comp y.val qt).congr_of_eventuallyEq
   filter_upwards [uo.mem_nhds y.property] with v hv
   change q v=H.flow.eval (-s) (q (P s v))
   rw [equiv (⟨v,hv⟩:U),fback]
 let ex:=chartAt Ω x
 let ey:=chartAt Ω y.val
 have sx:x∈ex.source:=mem_chart_source _ _
 have sy:y.val∈ey.source:=mem_chart_source _ _
 have r0:r (q x)=ex x:=rx.self_of_nhds
 let r':M→Ω:=fun p=>ey (P (-s) (ex.symm (r (H.flow.eval s p))))
 refine ⟨own,r',?_,?_⟩
 · have rs':ContMDiffAt STModel A₂ ∞ r (H.flow.eval s (q y.val)):=eq0 ▸ rs
   have r1:ContMDiffAt STModel A₂ ∞ (r ∘ H.flow.eval s) (q y.val):=rs'.comp _ (fs s).contMDiffAt
   have p0:(r ∘ H.flow.eval s) (q y.val)=ex x:=by rw [Function.comp_apply,←eq0,r0]
   have smx:ContMDiffAt A₂ A₂ ∞ ex.symm (ex x):=(contMDiffOn_chart_symm (I:=A₂) (x:=x)).contMDiffAt (ex.open_target.mem_nhds (ex.map_source sx))
   have r2:= (p0.symm ▸ smx).comp (q y.val) r1
   have r3:= (smooth (-s)).contMDiffAt.comp (q y.val) r2
   have py:(P (-s) ∘ (ex.symm ∘ (r ∘ H.flow.eval s))) (q y.val)=y.val:=by
     change P (-s) (ex.symm ((r ∘ H.flow.eval s) (q y.val)))=y.val
     rw [p0,ex.left_inv sx];exact back y.val
   have smy:ContMDiffAt A₂ A₂ ∞ ey y.val:=(contMDiffOn_chart (I:=A₂) (x:=y.val)).contMDiffAt (ey.open_source.mem_nhds sy)
   exact (py.symm ▸ smy).comp (q y.val) r3
 · filter_upwards [uo.mem_nhds y.property,tx.eventually rx,tx.eventually (ex.open_source.mem_nhds sx)] with v hv vr ve
   change ey (P (-s) (ex.symm (r (H.flow.eval s (q v)))))=ey v
   rw [←equiv (⟨v,hv⟩:U),vr,ex.left_inv ve,back]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_stationary_angular_orbit_of_an_actual_double_mark_transports_its_native_origin_reader_to_every_angle_of_the_orbit_in_the_same_open_material_registry

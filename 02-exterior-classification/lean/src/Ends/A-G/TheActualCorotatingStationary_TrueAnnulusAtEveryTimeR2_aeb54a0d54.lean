import C30RSeatEndsTheTrueOriginalStationaryKillingVectorInEveryDilatedCorotatingExtremeChartIsExactlyItsSmallTimeLegAndTheUnalteredPhysicalAngularVelocityWithNoRadialTerm
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.ChartCovariance ClassificationInput Tod4 WedgeEdge Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*} [TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

private theorem uniformPhysicalKomarTube
 {C:Type*}[TopologicalSpace C][CompactSpace C](G:ℝ→C→Prop)
 (at_angle:∀y:C,∃A:Set C,IsOpen A ∧ y∈A ∧ ∃w>0,∀r∈Ioo (0:ℝ) w,∀z∈A,G r z):
 ∃w>0,∀r∈Ioo (0:ℝ) w,∀z,G r z:=by
 classical
 let good:Set (ℝ×C):={q|0<q.1→G q.1 q.2}
 have whole:({0}:Set ℝ)×ˢ (univ:Set C)⊆interior good:=by
   rintro ⟨r,y⟩ ⟨hr,_⟩
   obtain rfl:r=0:=hr
   obtain ⟨A,ao,ay,w,wp,out⟩:=at_angle y
   apply mem_interior_iff_mem_nhds.mpr
   have shy:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.2∈A:=(continuous_snd.tendsto ((0:ℝ),y)).eventually (ao.mem_nhds ay)
   have short:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.1<w:=(continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds wp)
   filter_upwards [shy,short] with q qa qr using fun pos=>out q.1 ⟨pos,qr⟩ q.2 qa
 obtain ⟨U,V,uo,_,uz,vx,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior whole
 obtain ⟨a,ap,ball⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:ℝ))))
 refine ⟨a,ap,?_⟩
 intro r hr y
 have inB:r∈Metric.ball (0:ℝ) a:=by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2
 exact (show (r,y)∈good from interior_subset (inc ⟨ball inB,vx (mem_univ y)⟩)) hr.1

private theorem signedOriginalWriterFromItsRealAngularGaussianRoom
 {H:ClassificationInput (M:=M) (S:=S)}(J:ℝ→ℝ×C→M)
 (A:(i:C)→OriginalNativeChargedHorizonRoom H J i)[CompactSpace C]:
 ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀y:C,∀t:ℝ,ContMDiffAt (RModel.prod (RModel.prod PC)) STModel ∞
 (fun q:ℝ×(ℝ×C)=>J q.1 q.2) (r,t,y):=by
 classical
 apply uniformPhysicalKomarTube (fun r y=>∀t:ℝ,ContMDiffAt (RModel.prod (RModel.prod PC)) STModel ∞ (fun q:ℝ×(ℝ×C)=>J q.1 q.2) (r,t,y))
 intro i
 let e:=chartAt Y i
 let U:=e.source∩e ⁻¹' (A i).O
 have uo:IsOpen U:=e.continuousOn.isOpen_inter_preimage e.open_source (A i).op
 refine ⟨U,uo,⟨mem_chart_source _ _,(A i).ball (Metric.mem_closedBall_self (A i).positive.2.le)⟩,(A i).w,(A i).positive.1,?_⟩
 intro r hr y hy t
 let q:ℝ×(ℝ×C):=(r,t,y)
 let L:ℝ×(ℝ×C)→E:=fun w=>originalChargedNativePhaseVector (w.2.1,w.1,e w.2.2)
 have feet(w:ℝ×(ℝ×C)):(axisRead 0 (L w),axisRead 1 (L w),chargedGaussianAngleProjection (L w))=(w.2.1,w.1,e w.2.2):=by
   ext <;>simp [L,originalChargedNativePhaseVector,axisRead,chargedGaussianAngleProjection,chargedGaussianAngleInjection,eAxis]
 have hr₀:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
 have p₀:(L q)∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have f:=feet q
   change (axisRead 1 (L q)∈Ioo (-(A i).δ) (A i).δ) ∧ _ ∧ chargedGaussianAngleProjection (L q)∈(A i).O
   have fr:=congrArg (fun w:ℝ×(ℝ×Y)=>w.2.1) f
   have fa:=congrArg (fun w:ℝ×(ℝ×Y)=>w.2.2) f
   change axisRead 1 (L q)=r at fr;change chargedGaussianAngleProjection (L q)=e y at fa
   rw [fr,fa];exact ⟨⟨(neg_lt_zero.mpr hr₀).trans hr.1,hr.2.trans_le (A i).width⟩,mem_univ _,hy.2⟩
 have rs:=((A i).physical _ p₀).1
 have ec:ContMDiffAt PC PC ∞ e y:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds hy.1)
 have qr:ContMDiffAt (RModel.prod (RModel.prod PC)) RModel ∞ (fun w:ℝ×(ℝ×C)=>w.1) q:=contMDiffAt_fst
 have qt:ContMDiffAt (RModel.prod (RModel.prod PC)) RModel ∞ (fun w:ℝ×(ℝ×C)=>w.2.1) q:=contMDiffAt_fst.comp _ contMDiffAt_snd
 have qa:ContMDiffAt (RModel.prod (RModel.prod PC)) PC ∞ (fun w:ℝ×(ℝ×C)=>e w.2.2) q:=ec.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd)
 have ax(k:Ix4):ContMDiff RModel STModel ∞ (fun s:ℝ=>s • eAxis k):=contMDiff_iff_contDiff.mpr (by fun_prop)
 have an:ContMDiff PC STModel ∞ chargedGaussianAngleInjection:=contMDiff_iff_contDiff.mpr (by unfold chargedGaussianAngleInjection;fun_prop)
 have ls:ContMDiffAt (RModel.prod (RModel.prod PC)) STModel ∞ L q:=(((ax 0 _).comp q qt).add ((ax 1 _).comp q qr)).add ((an _).comp q qa)
 have eq:(fun w:ℝ×(ℝ×C)=>J w.1 w.2)=ᶠ[𝓝 q] (originalChargedGaussianAngularWriter J i ∘ L):=by
   have c₀:Continuous (fun w:ℝ×(ℝ×C)=>w.2.2):=continuous_snd.comp continuous_snd
   filter_upwards [(c₀.tendsto q).eventually (e.open_source.mem_nhds hy.1)] with w hw
   have f:=feet w
   have fr:=congrArg (fun w:ℝ×(ℝ×Y)=>w.2.1) f
   have ft:=congrArg (fun w:ℝ×(ℝ×Y)=>w.1) f
   have fa:=congrArg (fun w:ℝ×(ℝ×Y)=>w.2.2) f
   change axisRead 1 (L w)=w.1 at fr;change axisRead 0 (L w)=w.2.1 at ft;change chargedGaussianAngleProjection (L w)=e w.2.2 at fa
   change J w.1 w.2=J (axisRead 1 (L w)) (axisRead 0 (L w),e.symm (chargedGaussianAngleProjection (L w)))
   rw [fr,ft,fa,e.left_inv hw]
 exact (rs.comp q ls).congr_of_eventuallyEq eq

/-- The positive regular set used for the Hodge/Komar readings is
genuine and contains the entire scaled time axis. The radius is uniform
on the compact angular carrier; no bound is imposed on the physical
advanced clock. -/
theorem each_actual_normalized_corotating_spacetime_writer_is_smooth_inside_the_original_exterior_and_its_own_scaled_generator_maps_to_the_original_Killing_field_on_an_entire_positive_time_cylinder
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)(Γ:↥c.val→ℝ)(Φ:↥c.val×ℝ→↥c.val),
 ContMDiff PC RModel ∞ Γ→(∀y,0<Γ y)→ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 ∀B>0,∃η>0,∀i:↥c.val,
 let e:=chartAt Y i
 let ang:=chargedGaussianAngleProjection
 let plane:=fun w:ℝ×Y=>e (D.P.eval (orientedStationaryTime up w.1) (e.symm w.2))
 let gen:=fun z:Y=>fderiv ℝ plane (0,z) (1,0)
 let L:=fun ε:ℝ=>fun z:E=>(ε*orientedStationaryTime up 1) • eAxis 0+(gen (ang z)).1 • eAxis 2+(gen (ang z)).2 • eAxis 3
 let O:=((axisRead 1) ⁻¹' Ioo (0:ℝ) B)∩ang ⁻¹' e.target
 ContDiffOn ℝ ∞ (fun z:ℝ×E=>L z.1 z.2) (univ ×ˢ (ang ⁻¹' e.target)) ∧
 ∀ε∈Ioo (0:ℝ) η,let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
 ContMDiffOn STModel STModel ∞ X O ∧ MapsTo X O H.outside ∧ ∀z∈O,mfderiv STModel STModel X z (L ε z)=H.T (X z):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J A Γ Φ gs gp ps inv comm B bp
 obtain ⟨k,co⟩:=c.property
 have ck:connectedComponent k=c.val:=co
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (ck ▸ geom.2.1)
 obtain ⟨δ,dp,source⟩:=signedOriginalWriterFromItsRealAngularGaussianRoom J A
 obtain ⟨_,_,_,_,_,_,_,_,pSmooth,_,_,_,_,_,_,_,_,half,d,dt,flight⟩:=model
 obtain ⟨a,ap,j,pRead,_,_⟩:=half
 let v:=min δ (min a d)
 have vp:0<v:=lt_min dp (lt_min ap dt)
 obtain ⟨m,upper⟩:=(isCompact_range gs.continuous).bddAbove
 let G:=max 1 m
 have Gp:0<G:=zero_lt_one.trans_le (le_max_left _ _)
 have Bp:0<B+1:=bp.trans (lt_add_one _)
 refine ⟨v/(G*(B+1)),div_pos vp (mul_pos Gp Bp),?_⟩
 intro i e ang plane gen L O
 have motion(r:ℝ)(hr:r∈Ioo (0:ℝ) d)(s t:ℝ)(y:↥c.val):
    J r (s+t,D.P.eval t y)=H.flow.eval (orientedStationaryTime up t) (J r (s,y)):=
   (flight r ⟨(neg_lt_zero.mpr dt).trans hr.1,hr.2⟩ (s,y)).2.1 t
 obtain ⟨ls,_,ltrue⟩:=the_actual_stationary_generator_on_each_true_dilated_corotating_extreme_room_is_the_signed_small_time_leg_and_the_unchanged_smooth_angular_generator H J up (fun z=>D.P.eval z.1 z.2) pSmooth D.P.zero i Γ Φ inv comm d motion
 refine ⟨ls,?_⟩
 intro ε ep X
 let r:=fun z:E=>ε*(axisRead 1 z)
 let θ:=fun z:E=>e.symm (ang z)
 let y:=fun z:E=>Φ (θ z,-Real.log (r z))
 have raw(z:E)(hz:z∈O):Γ (y z)*r z∈Ioo (0:ℝ) v:=by
    have rp:0<axisRead 1 z:=hz.1.1
    have gr:Γ (y z)*axisRead 1 z<G*(B+1):=(mul_le_mul_of_nonneg_right ((upper (mem_range_self _)).trans (le_max_right _ _)) rp.le).trans_lt (mul_lt_mul_of_pos_left (hz.1.2.trans (lt_add_one B)) Gp)
    have small:= (mul_lt_mul_of_pos_left gr ep.1).trans ((lt_div_iff₀ (mul_pos Gp Bp)).mp ep.2)
    exact ⟨mul_pos (gp _) (mul_pos ep.1 rp),by dsimp only [r];linarith only [small,show Γ (y z)*(ε*axisRead 1 z)=ε*(Γ (y z)*axisRead 1 z) by ring]⟩
 have reg(z:E)(hz:z∈O):ContMDiffAt STModel STModel ∞ X z:=by
    have rp:0<r z:=mul_pos ep.1 hz.1.1
    have rs:ContDiffAt ℝ ∞ r z:=contDiffAt_const.mul (axisRead 1).contDiff.contDiffAt
    have az:ContMDiffAt STModel PC ∞ θ z:=((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds hz.2)).comp _ (contMDiff_iff_contDiff.mpr ang.contDiff).contMDiffAt
    have logS:ContDiffAt ℝ ∞ (fun q:E=> -Real.log (r q)) z:=(rs.log rp.ne').neg
    have ys:ContMDiffAt STModel PC ∞ y z:=(ps _).comp _ (az.prodMk (contMDiffAt_iff_contDiffAt.mpr logS))
    have ts:ContDiffAt ℝ ∞ (fun q:E=>axisRead 0 q/ε-1/r q) z:=((axisRead 0).contDiff.contDiffAt.div_const ε).sub (contDiffAt_const.div rs rp.ne')
    have high:=raw z hz
    have js:=source _ ⟨high.1,high.2.trans_le (min_le_left _ _)⟩ (y z) (axisRead 0 z/ε-1/r z)
    exact js.comp z (((gs _).comp _ ys |>.mul (contMDiffAt_iff_contDiffAt.mpr rs)).prodMk ((contMDiffAt_iff_contDiffAt.mpr ts).prodMk ys))
 refine ⟨fun z hz=>(reg z hz).contMDiffWithinAt,?_,?_⟩
 · intro z hz
   have high:=raw z hz
   let h:Γ (y z)*r z∈Ioo (0:ℝ) a:=⟨high.1,high.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
   change J (Γ (y z)*r z) (axisRead 0 z/ε-1/r z,y z)∈H.outside
   have eq:(j ⟨_,h⟩ (axisRead 0 z/ε-1/r z,y z)).val=J (Γ (y z)*r z) (axisRead 0 z/ε-1/r z,y z):=pRead _ _
   exact eq ▸ (j ⟨_,h⟩ (axisRead 0 z/ε-1/r z,y z)).property
 · intro z hz
   have high:=raw z hz
   exact ltrue ε ep.1 z hz.2 ⟨high.1,high.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ ((reg z hz).mdifferentiableAt (by simp))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_normalized_corotating_spacetime_writer_is_smooth_inside_the_original_exterior_and_its_own_scaled_generator_maps_to_the_original_Killing_field_on_an_entire_positive_time_cylinder

import C30RSeatEndsASmoothTimelikePhysicalLogarithmMeetsTheOriginalAcausalSectionAtOnlyOneHeightEvenWhenTheNativeClockOrientationIsNotSpecifiedR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- Connectedness is used only for a time orientation: no angular
projection is assumed invertible or supplied a preassigned sign. -/
theorem the_actual_timelike_velocity_of_a_smooth_physical_material_clock_has_the_future_sign_over_the_entire_same_connected_original_angular_body_if_it_does_at_one_real_angle
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ×C→M)(pc:IsPreconnected (univ:Set C))
 (sm:∀y:C,ContMDiffAt (RModel.prod I₂) STModel ∞ J (0,y))
 (neg:∀y:C,H.g (J (0,y)) (velocity (fun t:ℝ=>J (t,y)) 0) (velocity (fun t:ℝ=>J (t,y)) 0)<0)
 (y₀:C)(fy:FutureTimelike H.g H.timeDirection (J (0,y₀)) (velocity (fun t:ℝ=>J (t,y₀)) 0)):
 ∀y:C,FutureTimelike H.g H.timeDirection (J (0,y)) (velocity (fun t:ℝ=>J (t,y)) 0):=by
 classical
 let β:=fun y:C=>H.g (J (0,y)) (velocity (fun t:ℝ=>J (t,y)) 0) (H.timeDirection (J (0,y)))
 have nz(y:C):β y≠0:=by
   let V:=velocity (fun t:ℝ=>J (t,y)) 0
   have price:H.g (J (0,y)) V V<0:=neg y
   have vne:V≠0:=by intro h;rw [h,map_zero] at price;exact lt_irrefl _ price
   intro eq
   exact (not_le_of_gt (H.timelike_direction (J (0,y)))) (actualLorentz_causalPerp_nonnegative H.g H.lorentz (J (0,y)) V _ vne price.le eq)
 have bc:Continuous β:=continuous_iff_continuousAt.mpr (fun x=>by
   let e:=chartAt Ω x
   let p:=J (0,x)
   let φ:=extChartAt STModel p
   let G:=coordTensor H.g p
   let T:=writtenTime H.timeDirection p
   let dom:=fun z:ℝ×Ω=>(z.1,e.symm z.2)
   let Z:=φ∘J∘dom
   let inc:=fun y:C=>((0:ℝ),e y)
   let v:ℝ×Ω:=(1,0)
   have hx:x∈e.source:=mem_chart_source _ _
   have ep:ContinuousAt e x:=e.continuousAt hx
   have ds(y:C)(hy:y∈e.source):ContMDiffAt 𝓘(ℝ,ℝ×Ω) (RModel.prod I₂) ∞ dom (inc y):=by
     have eb:ContMDiffAt I₂ I₂ ∞ e.symm (e y):=(contMDiffOn_chart_symm (I:=I₂) (x:=x)).contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
     have f:ContMDiffAt 𝓘(ℝ,ℝ×Ω) RModel ∞ (Prod.fst:ℝ×Ω→ℝ) (inc y):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
     have s:ContMDiffAt 𝓘(ℝ,ℝ×Ω) I₂ ∞ (Prod.snd:ℝ×Ω→Ω) (inc y):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
     exact f.prodMk (eb.comp (inc y) s)
   have ix(y:C)(hy:y∈e.source):dom (inc y)=(0,y):=Prod.ext rfl (e.left_inv hy)
   have zs(y:C)(hy:y∈e.source)(hp:J (0,y)∈φ.source):ContDiffAt ℝ ∞ Z (inc y):=by
     have es:ContMDiffAt STModel STModel ∞ φ (J (0,y)):=contMDiffAt_extChartAt' (by simpa only [φ,extChartAt_source] using hp)
     have sd:ContMDiffAt (RModel.prod I₂) STModel ∞ (φ∘J) (dom (inc y)):=ix y hy ▸ es.comp _ (sm y)
     exact contMDiffAt_iff_contDiffAt.mp (sd.comp (inc y) (ds y hy))
   have pp:J (0,x)∈φ.source:=mem_extChartAt_source p
   have smooth:=zs x hx pp
   have ir:ContinuousAt inc x:=continuousAt_const.prodMk ep
   have cc:ContinuousAt (fun y:C=>J (0,y)) x:=(sm x).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
   have near:∀ᶠ y:C in 𝓝 x,y∈e.source ∧ J (0,y)∈φ.source:=by
     filter_upwards [e.open_source.mem_nhds hx,cc.eventually ((isOpen_extChartAt_source p).mem_nhds pp)] with z a b using ⟨a,b⟩
   have zz(y:C)(hy:y∈e.source):Z (inc y)=φ (J (0,y)):=by change φ (J (dom (inc y)))=_;rw [ix y hy]
   have trg:Z (inc x)∈φ.target:=zz x hx ▸ φ.map_source pp
   have q:∀ᶠ y:C in 𝓝 x,Z (inc y)∈φ.target:=near.mono (fun y hy=>zz y hy.1 ▸ φ.map_source hy.2)
   let V:=fun y:C=>fderiv ℝ Z (inc y) v
   have cV:ContinuousAt V x:=(smooth.continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.comp ir
   let D:=actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p (Subset.refl φ.target)
   have conv:=D.pair_tendsto trg (smooth.continuousAt.comp ir).tendsto q cV.tendsto
   have read(y:C)(hy:y∈e.source)(hp:J (0,y)∈φ.source):chartB G (Z (inc y)) (V y) (T (Z (inc y)))=β y:=by
     let c:=fun t:ℝ=>J (t,y)
     have sc:ContMDiffAt RModel STModel ∞ c 0:=(sm y).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
     have st:∀ᶠ t:ℝ in 𝓝 0,c t∈φ.source:=sc.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
     have zz':Z∘(fun t:ℝ=>(t,e y))=φ∘c:=by funext t;change φ (J (t,e.symm (e y)))=_;rw [e.left_inv hy];rfl
     have line:HasDerivAt (fun t:ℝ=>(t,e y)) v 0:=(hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (e y))
     have hd:HasDerivAt (φ∘c) (V y) 0:=zz' ▸ ((zs y hy hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
     have rd:H.g (c 0) (velocity c 0) (H.timeDirection (c 0))=chartB G (φ (c 0)) (fderiv ℝ (φ∘c) 0 1) (T (φ (c 0))):=
       (H.other_end_actual_any_native_C2_tube_reads_the_same_written_pairing_of_a_true_column_with_the_physical_time_direction c p 0 1 st hd.differentiableAt).symm
     change _=H.g (c 0) (velocity c 0) _
     rw [rd,zz y hy,hd.hasFDerivAt.fderiv]
     congr 1 <;> simp [c]
   change Tendsto β (𝓝 x) (𝓝 (β x))
   rw [←read x hx pp]
   exact conv.congr' (near.mono (fun y hy=>read y hy.1 hy.2)))
 intro y
 refine ⟨neg y,?_⟩
 change β y<0
 by_contra fail
 have hit:=pc.intermediate_value (mem_univ y₀) (mem_univ y) bc.continuousOn (show (0:ℝ)∈Icc (β y₀) (β y) from ⟨fy.2.le,le_of_not_gt fail⟩)
 obtain ⟨a,_,eq⟩:=hit
 exact nz a eq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_timelike_velocity_of_a_smooth_physical_material_clock_has_the_future_sign_over_the_entire_same_connected_original_angular_body_if_it_does_at_one_real_angle

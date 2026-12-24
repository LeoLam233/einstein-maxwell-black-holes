import C30RSeatEndsTheSmoothAngularMotionInAnArbitraryContinuousReceivingChartOfBothRindlerAxesIsAlreadyReadOnOneTruePositiveOrbitBeforeTakingAnyDerivativeAtThePossiblyMissingCornerR2
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- On either kind of actual marked mixed end the same old four-dimensional
Rindler patch has its own signed stationary generator. Only the action on the
REAL positive square and the old receiving chart enter. -/
theorem a_true_mixed_material_patch_itself_pays_its_full_smooth_signed_Killing_field_from_the_positive_time_law_and_no_prior_differentiability_of_its_angular_labels
 (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 ∃(O:Set E)(T:E→E),IsOpen O ∧ c30rTod5LiftArmScreen (A.θ i)∈O ∧ O⊆A.O ∧
   ContDiffOn ℝ ∞ T O ∧ ∀z∈O,0<z 0→0<z 1→mfderiv STModel STModel A.X z (T z)=H.T (A.X z):=by
 classical
 let θ:=A.θ
 let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 let α:E→L[ℝ]Ω:=(axisRead 0).prod (axisRead 1)
 let P:=fun w:ℝ×Ω=>θ (F (w.1,θ.symm w.2))
 let B:=originalErnstTwoNormalAction κ P
 have pc(y:Ω)(h:y∈θ.target):ContinuousAt P (0,y):=by
   have fs:ContinuousAt (fun w:ℝ×Ω=>F (w.1,θ.symm w.2)) (0,y):=fc.continuousAt.comp
      (continuousAt_fst.prodMk ((θ.symm.continuousAt h).comp continuousAt_snd))
   have set:F (0,θ.symm y)∈θ.source:=by rw [id₀];exact θ.map_target h
   exact (θ.continuousAt set).comp (f:=fun w:ℝ×Ω=>F (w.1,θ.symm w.2)) fs
 have pid(y:Ω)(h:y∈θ.target):P (0,y)=y:=by change θ (F (0,θ.symm y))=y;rw [id₀,θ.right_inv h]
 have vals(a b:ℝ)(y:Ω):α (originalErnstAngularCoordinateLift a b y)=(a,b) ∧ β (originalErnstAngularCoordinateLift a b y)=y:=by
   constructor <;> ext <;> simp [α,β,originalErnstAngularCoordinateLift,axisRead,eAxis]
 have bid(x:E)(h:β x∈θ.target):B (0,x)=x:=by
   change originalErnstAngularCoordinateLift (Real.exp (κ*0)*(x 0)) (Real.exp (-(κ*0))*(x 1)) (P (0,β x))=x
   rw [pid _ h];ext j;fin_cases j <;> simp [originalErnstAngularCoordinateLift,β,axisRead,eAxis]
 have bc(x:E)(h:β x∈θ.target):ContinuousAt B (0,x):=by
   let z:ℝ×E→ℝ×Ω:=fun w=>(w.1,β w.2)
   have zc:Continuous z:=continuous_fst.prodMk (β.continuous.comp continuous_snd)
   have al:ContinuousAt (P∘z) (0,x):=(pc (β x) h).comp (f:=z) zc.continuousAt
   have k:ContinuousAt (fun w:ℝ×E=>κ*w.1) (0,x):=continuousAt_const.mul continuousAt_fst
   have j(l:Ix4):ContinuousAt (fun w:ℝ×E=>w.2 l) (0,x):=((axisRead l).continuous.comp continuous_snd).continuousAt
   exact (((((Real.continuous_exp.continuousAt.comp k).mul (j 0)).smul continuousAt_const).add
       (((Real.continuous_exp.continuousAt.comp k.neg).mul (j 1)).smul continuousAt_const)).add
       (al.fst.smul continuousAt_const)).add (al.snd.smul continuousAt_const)
 let V:Set E:=(A.O:Set E) ∩ (α ⁻¹'truePositiveNormalSquare η ∩ β ⁻¹'θ.target)
 have vo:IsOpen V:=A.O.isOpen.inter (((isOpen_Ioo.prod isOpen_Ioo).preimage α.continuous).inter (θ.open_target.preimage β.continuous))
 have stationary(x:E)(hx:x∈V):∀ᶠ w:ℝ×E in 𝓝 (0,x),A.X (B w)=H.flow.eval w.1 (A.X w.2):=by
   have tb:Tendsto B (𝓝 (0,x)) (𝓝 x):=by simpa only [bid x hx.2.2] using (bc x hx.2.2).tendsto
   have zc:ContinuousAt (fun w:ℝ×E=>β w.2) (0,x):=(β.continuous.comp continuous_snd).continuousAt
   have br:ContinuousAt (fun w:ℝ×E=>θ.symm (β w.2)) (0,x):=(θ.symm.continuousAt hx.2.2).comp (f:=fun w:ℝ×E=>β w.2) zc
   have anti:ContinuousAt (fun w:ℝ×E=>F (w.1,θ.symm (β w.2))) (0,x):=fc.continuousAt.comp (f:=fun w:ℝ×E=>(w.1,θ.symm (β w.2))) (continuousAt_fst.prodMk br)
   have ft:F (0,θ.symm (β x))∈θ.source:=by rw [id₀];exact θ.map_target hx.2.2
   filter_upwards [tb (vo.mem_nhds hx),continuous_snd.continuousAt (vo.mem_nhds hx),anti (θ.open_source.mem_nhds ft)] with w hb hw ha
   have r₁:α (B w)=(Real.exp (κ*w.1)*(w.2 0),Real.exp (-(κ*w.1))*(w.2 1)):= (vals _ _ _).1
   have r₂:β (B w)=P (w.1,β w.2):=(vals _ _ _).2
   have tang:θ.symm (β (B w))=F (w.1,θ.symm (β w.2)):=by rw [r₂];exact θ.left_inv ha
   have read(z:E)(hz:z∈V):A.X z=Y (α z,θ.symm (β z)):= (A.positive_room z hz.1 hz.2.1.1.1 hz.2.1.2.1).2.2.1
   rw [read _ hb,read _ hw,r₁,tang]
   exact act (α w.2) hw.2.1 w.1 (r₁ ▸ hb.2.1) _
 let r:=min A.ζ η/2
 have rp:0<r:=half_pos (lt_min A.positive ep)
 have ra:r<A.ζ:=(half_lt_self (lt_min A.positive ep)).trans_le (min_le_left _ _)
 have re:r<η:=(half_lt_self (lt_min A.positive ep)).trans_le (min_le_right _ _)
 let j:=originalErnstAngularCoordinateLift r r
 let origin:=c30rTod5LiftArmScreen (θ i)
 have b₀:β origin=θ i:=by ext <;> simp [β,origin,c30rTod5LiftArmScreen,axisRead,eAxis]
 have jr:j (θ i)=origin+r • (eAxis 0+eAxis 1):=by dsimp only [j,origin,originalErnstAngularCoordinateLift,c30rTod5LiftArmScreen];module
 have jc:Continuous j:=by
   change Continuous (fun z:Ω=>r • eAxis 0+r • eAxis 1+z.1 • eAxis 2+z.2 • eAxis 3)
   fun_prop
 let O: Set E:=(A.O:Set E) ∩ (β ⁻¹'θ.target ∩ ((j∘β)⁻¹'(A.O:Set E) ∩ ({z|z 0<η}∩{z|z 1<η})))
 have oo:IsOpen O:=A.O.isOpen.inter ((θ.open_target.preimage β.continuous).inter ((A.O.isOpen.preimage (jc.comp β.continuous)).inter
   ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))))
 have ii:origin∈O:=by
   have fo:=A.foot i A.center
   have inj:β origin∈θ.target:=by rw [b₀];exact θ.map_source (A.use A.center)
   refine ⟨A.in_chart fo,inj,?_,?_,?_⟩
   · change j (β origin)∈A.O;rw [b₀,jr];exact A.inside _ fo r ⟨rp.le,ra.le⟩
   · simpa [origin,c30rTod5LiftArmScreen,eAxis] using ep
   · simpa [origin,c30rTod5LiftArmScreen,eAxis] using ep
 have st(x:E)(hx:x∈O):ContDiffAt ℝ ∞ P (0,β x):=by
   have live:j (β x)∈V:=by
     refine ⟨hx.2.2.1,?_,?_⟩
     · change α (j (β x))∈truePositiveNormalSquare η;rw [(vals r r _).1];exact ⟨⟨rp,re⟩,rp,re⟩
     · change β (j (β x))∈θ.target;rw [(vals r r _).2];exact hx.2.1
   have active:=stationary (j (β x)) live
   let z:ℝ×Ω→ℝ×E:=fun w=>(w.1,j w.2)
   have zc:Continuous z:=continuous_fst.prodMk (jc.comp continuous_snd)
   apply the_two_normal_stationary_motion_in_this_same_angular_room_is_jointly_smooth_because_one_real_positive_transverse_sheet_reads_it_through_the_original_isometry H A.X κ r r (β x) P (pid _ hx.2.1) (pc _ hx.2.1) (A.positive_room _ live.1 live.2.1.1.1 live.2.1.2.1).1
   filter_upwards [zc.continuousAt.tendsto.eventually active] with w hw
   have ev:=vals r r w.2
   change A.X (originalErnstAngularCoordinateLift (Real.exp (κ*w.1)*((j w.2) 0)) (Real.exp (-(κ*w.1))*((j w.2) 1)) (P (w.1,β (j w.2))))=_ at hw
   rw [show (j w.2) 0=r from congrArg Prod.fst ev.1,show (j w.2) 1=r from congrArg Prod.snd ev.1,ev.2] at hw
   exact hw
 let U:Set E:={z|z∈O ∧ 0<z 0 ∧ 0<z 1}
 have ov(z:E)(hz:z∈U):z∈V:=⟨hz.1.1,⟨⟨hz.2.1,hz.1.2.2.2.1⟩,hz.2.2,hz.1.2.2.2.2⟩,hz.1.2.1⟩
 obtain ⟨smooth,orig⟩:=the_same_actual_two_normal_angular_motion_has_one_smooth_signed_material_generator_and_the_true_spacetime_generator_on_every_live_ordinary_point
   H A.X κ P O U (fun _ hz=>hz.1) st (fun x hx=>pid _ hx.1.2.1) (fun x hx=>(A.positive_room x hx.1.1 hx.2.1 hx.2.2).1.1)
   (fun x hx=>((continuous_id.prodMk (continuous_const (y:=x))).tendsto (0:ℝ)).eventually (stationary x (ov x hx)))
 exact ⟨O,genuineMaterialActionGenerator B,oo,ii,fun _ hz=>hz.1,smooth,fun z hz ha hb=>orig z ⟨hz,ha,hb⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_mixed_material_patch_itself_pays_its_full_smooth_signed_Killing_field_from_the_positive_time_law_and_no_prior_differentiability_of_its_angular_labels

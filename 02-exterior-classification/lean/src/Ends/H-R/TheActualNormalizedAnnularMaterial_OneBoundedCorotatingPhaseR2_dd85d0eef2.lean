import C30RSeatEndsOneAndTheSameCountedChargedGaussianMetricHasItsActualFullFourDimensionalCorotatingEndModelUnderTheComposedPhysicalJacobianR5
import C30RSeatEndsEveryActualNativeRescaledAnnulusOfTheOneCountedExtremeGaussianWriterHasAUniformLinearMetricAndFaradayJetPriceOverTheEntireUnboundedMaterialTimeLine
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

local notation "Z" => actualNHSpacetimePhase Y

def originalLinearPhaseReading (p:E):ℝ×(ℝ×Y):=(axisRead 0 p,axisRead 1 p,chargedGaussianAngleProjection p)

def actualChargedCorotatingReceiver (i k:C)(Γ:C→ℝ)(Φ:C×ℝ→C)(p:ℝ×E):E:=
 let z:=originalLinearPhaseReading p.2
 let x:=(chartAt Y i).symm z.2.2
 originalChargedNativePhaseVector (z.1-1/z.2.1,Γ x*z.2.1,(chartAt Y k) (Φ (x,p.1-Real.log z.2.1)))

def originalChargedScaledCorotatingEvent {H:Type*}(J:ℝ→ℝ×C→H)(i:C)(Γ:C→ℝ)(Φ:C×ℝ→C)(ε:ℝ)(p:E):H:=
 let z:=originalLinearPhaseReading p
 let u:=(chartAt Y i).symm z.2.2
 let r:=ε*z.2.1
 let x:=Φ (u,-Real.log r)
 J (Γ x*r) (z.1/ε-1/r,x)

theorem the_actual_periodic_material_action_has_one_compact_representative_of_each_original_logarithmic_phase_simultaneously_on_the_whole_angle
 (Φ:C×ℝ→C)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))(T:ℝ)(tp:0<T)(period:∀y,Φ (y,T)=y):
 ∃ f:ℝ→ℝ,∀ε:ℝ,f ε∈Icc (0:ℝ) T ∧ ∀u>0,∀y,Φ (y,f ε-Real.log u)=Φ (y,-Real.log ε-Real.log u):=by
 let n:=fun ε:ℝ=>(⌊(-Real.log ε)/T⌋:ℤ)
 let f:=fun ε:ℝ=>-Real.log ε-(n ε:ℝ)*T
 refine ⟨f,?_⟩
 intro ε
 have lo:(n ε:ℝ)*T≤ -Real.log ε:=(le_div_iff₀ tp).mp (Int.floor_le _)
 have hi:-Real.log ε<((n ε:ℝ)+1)*T:=(div_lt_iff₀ tp).mp (Int.lt_floor_add_one _)
 refine ⟨⟨by dsimp only [f];linarith only [lo],by dsimp only [f];linarith only [hi]⟩,?_⟩
 intro u _ y
 have per:Periodic (fun t:ℝ=>Φ (y,t)) T:=fun t=>(grp y t T).trans (period _)
 have eq:Φ (y,f ε)=Φ (y,-Real.log ε):=per.sub_int_mul_eq (x:=-Real.log ε) (n ε)
 rw [sub_eq_add_neg,sub_eq_add_neg,grp,grp,eq]

theorem the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (i k:C)(p:ℝ×E)
 (pos:0<axisRead 1 p.2)(launch:chargedGaussianAngleProjection p.2∈(chartAt Y i).target)
 (receives:Φ ((chartAt Y i).symm (chargedGaussianAngleProjection p.2),p.1-Real.log (axisRead 1 p.2))∈(chartAt Y k).source):
 ContDiffAt ℝ ∞ (actualChargedCorotatingReceiver i k Γ Φ) p:=by
 let e:=chartAt Y i;let c:=chartAt Y k
 let r:=fun q:ℝ×E=>axisRead 1 q.2
 let t:=fun q:ℝ×E=>axisRead 0 q.2
 let a:=fun q:ℝ×E=>chargedGaussianAngleProjection q.2
 let x:=fun q:ℝ×E=>(q.1-Real.log (r q),a q)
 let phi:=fun z:ℝ×Y=>c (Φ (e.symm z.2,z.1))
 have rs:ContDiffAt ℝ ∞ r p:=(axisRead 1).contDiff.contDiffAt.comp p contDiffAt_snd
 have ts:ContDiffAt ℝ ∞ t p:=(axisRead 0).contDiff.contDiffAt.comp p contDiffAt_snd
 have as₀:ContDiffAt ℝ ∞ a p:=chargedGaussianAngleProjection.contDiff.contDiffAt.comp p contDiffAt_snd
 have xS:ContDiffAt ℝ ∞ x p:=(contDiffAt_fst.sub (rs.log pos.ne')).prodMk as₀
 have ph:ContDiffAt ℝ ∞ phi (x p):=(the_genuine_all_time_drift_flow_read_in_distinct_source_and_target_angular_charts_has_its_exact_time_velocity_and_true_transported_spatial_columns W Φ sm ic i k (x p) launch receives).1
 have den:ContDiffAt ℝ ∞ (Γ ∘ e.symm) (a p):=contMDiffAt_iff_contDiffAt.mp ((gs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds launch)))
 have pre:ContDiffAt ℝ ∞ (fun q:ℝ×E=>(t q-1/r q,Γ (e.symm (a q))*r q,phi (x q))) p:=
   (ts.sub (contDiffAt_const.div rs pos.ne')).prodMk (((den.comp p as₀).mul rs).prodMk (ph.comp p xS))
 have lin:ContDiff ℝ ∞ originalChargedNativePhaseVector:=by unfold originalChargedNativePhaseVector;fun_prop
 exact lin.contDiffAt.comp p pre

theorem the_original_corotating_event_of_any_small_actual_dilation_is_literally_the_same_spacetime_event_in_the_bounded_phase_receiving_gaussian_chart
 (J:ℝ→ℝ×C→M)(i k:C)(Γ:C→ℝ)(Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (ε s:ℝ)(ep:0<ε)(p:E)(rp:0<axisRead 1 p)
 (equal:∀u>0,∀y,Φ (y,s-Real.log u)=Φ (y,-Real.log ε-Real.log u))
 (received:Φ ((chartAt Y i).symm (chargedGaussianAngleProjection p),s-Real.log (axisRead 1 p))∈(chartAt Y k).source):
 originalChargedGaussianAngularWriter J k (actualNHDilation ε (actualChargedCorotatingReceiver i k Γ Φ (s,p)))=
  originalChargedScaledCorotatingEvent J i Γ Φ ε p:=by
 let t:=axisRead 0 p;let r:=axisRead 1 p;let a:=chargedGaussianAngleProjection p
 let y:=(chartAt Y i).symm a
 let x:=Φ (y,s-Real.log r);let c:=chartAt Y k
 let E₀:=originalChargedNativePhaseVector (t-1/r,Γ y*r,c x)
 have fv:axisRead 0 E₀=t-1/r:=by simp [E₀,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have fr:axisRead 1 E₀=Γ y*r:=by simp [E₀,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have fa:chargedGaussianAngleProjection E₀=c x:=by ext <;>simp [E₀,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 obtain ⟨dt,dr,d₂,d₃⟩:=actualNH_same_native_dilation_axis_reads ε E₀
 have da:chargedGaussianAngleProjection (actualNHDilation ε E₀)=c x:=(Prod.ext d₂ d₃).trans fa
 have side:Φ (y,-Real.log (ε*r))=x:=by rw [Real.log_mul ep.ne' rp.ne',neg_add,← sub_eq_add_neg];exact (equal r rp y).symm
 have invY:Γ x=Γ y:=inv _ _
 change J (axisRead 1 (actualNHDilation ε E₀)) (axisRead 0 (actualNHDilation ε E₀),c.symm (chargedGaussianAngleProjection (actualNHDilation ε E₀)))=
    J (Γ (Φ (y,-Real.log (ε*r)))*(ε*r)) (t/ε-1/(ε*r),Φ (y,-Real.log (ε*r)))
 rw [side,invY,dt,dr,da,fr,fv,c.left_inv received]
 rw [show ε*(Γ y*r)=Γ y*(ε*r) by ring,show ε⁻¹*(t-1/r)=t/ε-1/(ε*r) by field_simp [ep.ne',rp.ne'] <;>ring]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_periodic_material_action_has_one_compact_representative_of_each_original_logarithmic_phase_simultaneously_on_the_whole_angle
#print axioms EMClassification.C30RSeatEnds.the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window
#print axioms EMClassification.C30RSeatEnds.the_original_corotating_event_of_any_small_actual_dilation_is_literally_the_same_spacetime_event_in_the_bounded_phase_receiving_gaussian_chart

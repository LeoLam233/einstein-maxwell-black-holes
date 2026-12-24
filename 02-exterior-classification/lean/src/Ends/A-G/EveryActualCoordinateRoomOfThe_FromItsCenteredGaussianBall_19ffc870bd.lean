import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen
import C30RSeatEndsEachOriginalDegenerateEinsteinMaxwellHorizonRoomWithItsActualSolenoidalDensitySatisfiesTheFullMetricFlowVariationLawOfItsOwnPhysicalDriftR6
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


noncomputable def actualOriginalChargedTangentGramCLM
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (x:C):Y→L[ℝ]Y→L[ℝ]ℝ:=
 let e:=chartAt Y x;let d:=mfderiv PC PC e x
 (originalChargedAngularGram (A x).A (chargedGaussianAngleInjection (e x))).bilinearComp d d

def actualOriginalChargedFullRoomGram
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (i:C)(z:Y):Y→L[ℝ]Y→L[ℝ]ℝ:=
 let e:=chartAt Y i;let d:=mfderiv PC PC e.symm z
 (actualOriginalChargedTangentGramCLM A (e.symm z)).bilinearComp d d

/-- The angular integration rooms may be smaller than the original charts.
Even on the rest of an original chart, its actual inverse differential
still pulls back the same positive physical metric smoothly. -/
theorem each_true_full_angular_chart_of_the_genuine_charged_horizon_reads_the_same_smooth_positive_physical_tangent_Gram_on_its_entire_target
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 (∀x:C,∀v w:Y,actualOriginalChargedTangentGramCLM A x v w=actualOriginalChargedTangentGramCLM A x w v) ∧
 (∀x:C,∀v:Y,v≠0→0<actualOriginalChargedTangentGramCLM A x v v) ∧
 ∀i:C,∀y∈(chartAt Y i).target,∀v w:Y,ContDiffAt ℝ ∞ (fun q=>actualOriginalChargedFullRoomGram A i q v w) y:=by
 classical
 have center(x:C):chargedGaussianAngleInjection (chartAt Y x x)∈originalChargedGaussianWrittenRoom (A x).δ (A x).O:=by
   let e:=chartAt Y x;let y:=e x
   have h:actualSingleNullCollarRead (chargedGaussianAngleInjection y)=(0,0,y):=by
     ext <;> simp [chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,h]
   have hδ:0<(A x).δ:=(A x).positive.1.trans_le (A x).width
   exact ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,mem_univ _,(A x).ball (Metric.ball_subset_closedBall (Metric.mem_ball_self (A x).positive.2))⟩
 refine ⟨?_,?_,?_⟩
 · intro x u v
   let e:=chartAt Y x;let d:=mfderiv PC PC e x
   change originalChargedAngularGram _ _ (d u) (d v)=originalChargedAngularGram _ _ (d v) (d u)
   rw [originalChargedAngularGram_apply,originalChargedAngularGram_apply]
   unfold chargedTrueScreenG;ring
 · intro x v vne
   let e:=chartAt Y x;let d:=mfderiv PC PC e x
   have xs:x∈e.source:=mem_chart_source Y x
   have et:e x∈e.target:=e.map_source xs
   have de:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_source.mem_nhds xs)).mdifferentiableAt (by simp)
   have dback:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_target.mem_nhds et)).mdifferentiableAt (by simp)
   have dv:d v≠0:=by
     intro h
     have eq:(e.symm:Y→C) ∘ (e:C→Y)=ᶠ[𝓝 x] id:=by
       filter_upwards [e.open_source.mem_nhds xs] with p hp
       exact e.left_inv hp
     have q:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(e.symm:Y→C)) (f:=(e:C→Y)) x dback de v
     rw [eq.mfderiv_eq,mfderiv_id] at q
     change v=mfderiv PC PC e.symm (e x) (d v) at q
     exact vne (q.trans (by rw [h,map_zero]))
   have pos:=(owns x).1.2.2.2.2.2 (chargedGaussianAngleInjection (e x)) (center x)
   let f:=(A x).A;let z:=chargedGaussianAngleInjection (e x)
   let a:=f.a z;let b:=f.b z;let c:=f.c z;let w:=d v
   have a0:0<a:=pos.1
   have det:0<a*c-b^2:=pos.2
   have nn:0<(a*w.1+b*w.2)^2+(a*c-b^2)*w.2^2:=by
     by_cases h:w.2=0
     · have hn:w.1≠0:=fun h1=>dv (Prod.ext h1 h)
       simpa only [h,mul_zero,add_zero,zero_pow (by decide : 2≠0)] using sq_pos_of_ne_zero (mul_ne_zero a0.ne' hn)
     · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos det (sq_pos_of_ne_zero h))
   change 0<originalChargedAngularGram f z w w
   rw [originalChargedAngularGram_apply]
   change 0<a*w.1*w.1+b*(w.1*w.2+w.2*w.1)+c*w.2*w.2
   apply (mul_pos_iff_of_pos_left a0).mp
   nlinarith only [nn]
 · intro i y hy v w
   let e:=chartAt Y i;let k:=e.symm y;let c:=chartAt Y k
   let B:=Metric.ball (c k) (A k).d
   let σ:=chargedGaussianNativeAngularChange i k
   have ck:k∈c.source:=mem_chart_source Y _
   have srch:e.symm y∈c.source:=ck
   have map0:σ y=c k:=rfl
   have pt:σ y∈B:=map0.symm ▸ Metric.mem_ball_self (A k).positive.2
   have known:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane i k y hy srch
   have sm:ContDiffAt ℝ ∞ σ y:=known.1
   have good:∀ᶠ q in 𝓝 y,q∈e.target ∧ e.symm q∈c.source ∧ σ q∈B:=by
     filter_upwards [e.open_target.mem_nhds hy,(show ContinuousAt (e.symm:Y→C) y from e.continuousAt_symm hy).preimage_mem_nhds (c.open_source.mem_nhds ck),sm.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds pt)] with q h k b
     exact ⟨h,k,b⟩
   let G:=originalChargedAngularGram (A k).A ∘ chargedGaussianAngleInjection
   have hG:ContDiffAt ℝ ∞ G (σ y):=(each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde k (σ y) pt).1
   have du(a:Y):ContDiffAt ℝ ∞ (fun q=>fderiv ℝ σ q a) y:=(sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   have smooth:ContDiffAt ℝ ∞ (fun q=>G (σ q) (fderiv ℝ σ q v) (fderiv ℝ σ q w)) y:=((hG.comp y sm).clm_apply (du v)).clm_apply (du w)
   apply smooth.congr_of_eventuallyEq
   filter_upwards [good] with q h
   let u:=mfderiv PC PC e.symm q
   have ic:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)).contMDiffAt (e.open_target.mem_nhds h.1)).mdifferentiableAt (by simp)
   have oc:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=k)).contMDiffAt (c.open_source.mem_nhds h.2.1)).mdifferentiableAt (by simp)
   have dz(a:Y):fderiv ℝ σ q a=mfderiv PC PC c (e.symm q) (u a):=by
     have eq:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(c:C→Y)) (f:=(e.symm:Y→C)) q oc ic a
     rw [mfderiv_eq_fderiv] at eq;exact eq
   change actualOriginalChargedTangentGram A (e.symm q) (u v) (u w)=G (σ q) (fderiv ℝ σ q v) (fderiv ℝ σ q w)
   rw [dz,dz]
   exact every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A k (e.symm q) h.2.1 h.2.2 _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_full_angular_chart_of_the_genuine_charged_horizon_reads_the_same_smooth_positive_physical_tangent_Gram_on_its_entire_target

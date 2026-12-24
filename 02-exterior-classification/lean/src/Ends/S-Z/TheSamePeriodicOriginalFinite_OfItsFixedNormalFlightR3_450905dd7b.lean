import C30RSeatEndsAtEveryFiniteMarkOfTheVerySamePeriodicGaussianArmTheFixedOriginalNormalExponentialAndOneTrueReturnProduceASmoothProductRadiusCutRootAtAnArbitrarilySmallPositiveAxisWithItsExactPhysicalEventR2
import C30RSeatEndsAtTheActualPositiveFiniteAxisTheInvariantProductAndOriginalAngularMarkAreATwoSidedSmoothCoordinateChangeOfTheSameGaussianRoomAndReadExactlyItsPhysicalExteriorSideR3
import C30RSeatEndsTheRegisteredOriginalFiniteGaussianInverseAlreadyReadsEveryNearbySpacetimeEventInTheOldRadiusAndAnglesOfTheSameOrdinaryMarkAndKeepsItsOutsideSignR3
import C30RSeatEndsAtEachPositiveInvariantProductTheLiftedFiniteGaussianRootIsARealIntegerStationaryTranslateOfTheSameFixedPhysicalNormalReaderWithTheVerySameAngularLabelR2
import C30RSeatEndsTheSamePhysicalInverseAtAFiniteOldAxisAndItsProductRadiusChangeOfCoordinatesRegisterEveryNearbyOldSectionEventAndEveryPositiveInwardRadiusInTheOriginalAngularRoomR2
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge GeodesicPath
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => ((ℝ×Ω)×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
/-- Same finite mark, same fixed exponential.  The parameter d is the actual
product of its two normal legs. The integer shift is a genuine stationary
translation and does not identify two different physical section events. -/
def ActualMaterialProductExhaustionAtAnOrdinaryFiniteMark
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T S₀ t:ℝ)(y:C)
    (D:ActualNativeGaussianFermiWriter H J κ T y):Prop:=
  let u:=(chartAt Ω y) y;let x:ℝ×Ω:=(0,u)
  ∀δ>0,∃n:ℕ,let a:=Real.exp (κ*(t-(n:ℝ)*T));let F:=actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e
    0<a ∧ a<δ ∧ ∃h:ℝ×Ω→ℝ,h x=a ∧ ContDiffAt ℝ ∞ h x ∧
      let X:=fun z:ℝ×Ω=>(z,h z);let Y:=F ∘ X
      Y x=V (t,y) ∧ ContinuousAt Y x ∧
      (∀ᶠ z in 𝓝 x,0<h z ∧ actualFiniteProductToNormal (X z)∈D.U) ∧
      (∀ᶠ w:Z in 𝓝 (x,a),∀q:H.outside,q.val=F w→(q∈G↔w.2=h w.1)) ∧
      (∀ᶠ z in 𝓝 x,0<z.1→let η:=actualFiniteProductToNormal (X z)
        let p:=actualArmSpacetimeRead J κ y (D.e η)
        p∈H.outside ∧ Y z=H.flow.eval ((n:ℝ)*S₀) p ∧ ∃q:H.outside,q.val=Y z ∧ q∈G) ∧
      ∀N∈𝓝 u,∀d>0,∀ᶠ m:M in 𝓝 (V (t,y)),∀q:H.outside,q.val=m→q∈G→∃r∈Ioo (0:ℝ) d,∃i∈N,Y (r,i)=m

theorem every_true_finite_mark_on_the_original_periodic_ordinary_axis_exhausts_its_entire_nearby_section_in_the_invariant_product_of_the_two_fixed_normal_legs_and_the_original_angular_screen
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T S₀ t:ℝ)(y:C)
    (D:ActualNativeGaussianFermiWriter H J κ T y)(kp:0<κ)(tp:0<T)
    (price:ActualRegularLogGaussianPrice H V J κ t y)(j0:∀w,J 0 w=V w)
    (vs:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) STModel ∞ V)(ρ:M→ℝ)
    (rs:ContMDiffAt STModel RModel ∞ ρ (V (t,y)))(zero:ρ (V (t,y))=0)
    (read:∀ᶠ p:M in 𝓝 (V (t,y)),∀q:H.outside,q.val=p→(q∈G↔ρ p=0))
    (trans:mfderiv STModel RModel ρ (V (t,y)) (mfderiv (RModel.prod 𝓘(ℝ,Ω)) STModel V (t,y) (1,0))≠0)
    (signed:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J w.1 w.2∈H.outside↔0<w.1)
    (step:∀r l (i:C),J r (l,i)∈H.outside→J r (l+T,i)=H.flow.eval S₀ (J r (l,i))):
    ActualMaterialProductExhaustionAtAnOrdinaryFiniteMark H G V J κ T S₀ t y D:=by
  classical
  unfold ActualMaterialProductExhaustionAtAnOrdinaryFiniteMark
  intro u x δ dp
  obtain ⟨n,ap,small,fixed,base,ef,eb,at0,h,h0,hs,positive,root⟩:=
    the_fixed_completed_gaussian_reader_at_an_arbitrary_actual_finite_axis_mark_pays_its_positive_smooth_product_radius_height_at_every_requested_smallness_and_realizes_the_exact_old_finite_event H G V J κ T t y D kp tp price j0 vs ρ rs zero read trans δ dp
  let s:=(n:ℝ)*T;let a:=Real.exp (κ*(t-s));let v:=materialFiniteNormalPoint a 0 u
  have clock:Real.log a/κ+s=t:=by dsimp only [a];rw [Real.log_exp];field_simp [kp.ne'] <;> ring
  let F:=actualFiniteNormalToGaussian κ s ∘ D.e ∘ actualFiniteProductToNormal
  let B:=actualFiniteNormalToProduct ∘ D.e.symm ∘ actualFiniteGaussianToNormal κ s
  obtain ⟨f0,b0,fs,bs,_,right,half⟩:=
    the_change_from_the_actual_invariant_product_at_a_finite_positive_affine_axis_to_its_original_gaussian_clock_and_radius_is_a_two_sided_smooth_germ_preserving_the_exact_positive_half κ s a u kp ap D.e D.U D.U.isOpen D.source base fixed ef eb (fun v hv=>(D.properties v hv).2.1)
  rw [clock] at f0 b0 bs right
  change F (x,a)=(x,t) at f0
  change B (x,t)=(x,a) at b0
  let K:=fun w:Z=>J w.1.1 (w.2,(chartAt Ω y).symm w.1.2)
  obtain ⟨_,kc,rad,L,lc,rec,_⟩:=
    the_genuine_original_finite_gaussian_inverse_at_this_mark_gives_a_two_sided_physical_event_reader_in_its_original_time_and_angle_and_detects_its_signed_radial_half H V J κ t y price j0 signed
  have fC:Tendsto F (𝓝 (x,a)) (𝓝 (x,t)):=by simpa only [f0] using (show ContinuousAt F (x,a) from fs.continuousAt).tendsto
  have bC:Tendsto B (𝓝 (x,t)) (𝓝 (x,a)):=by simpa only [b0] using (show ContinuousAt B (x,t) from bs.continuousAt).tendsto
  let X:=fun z:ℝ×Ω=>(z,h z)
  let Y:=fun z:ℝ×Ω=>K (F (X z))
  have hf:h x=a:=h0
  have X0:X x=(x,a):=Prod.ext rfl hf
  have Xc:ContinuousAt X x:=continuousAt_id.prodMk hs.continuousAt
  have Xt:Tendsto X (𝓝 x) (𝓝 (x,a)):=X0 ▸ Xc.tendsto
  have cy:ContinuousAt Y x:=by
    have fk:ContinuousAt (K ∘ F) (x,a):=(show ContinuousAt K (F (x,a)) from f0.symm ▸ kc).comp (f:=F) fs.continuousAt
    exact (show ContinuousAt (K ∘ F) (X x) from X0.symm ▸ fk).comp (f:=X) Xc
  have mm:ContDiffAt ℝ ∞ actualFiniteProductToNormal (x,a):=by
    unfold actualFiniteProductToNormal materialFiniteNormalPoint
    change ContDiffAt ℝ ∞ (fun w:Z=>w.2 • eAxis 0+(w.1.1/w.2) • eAxis 1+w.1.2.1 • eAxis 2+w.1.2.2 • eAxis 3) (((0:ℝ),u),a)
    fun_prop (disch:=exact ap.ne')
  have m0:actualFiniteProductToNormal (x,a)=v:=by change materialFiniteNormalPoint a (0/a) u=v;simp [v]
  have good:∀ᶠ z in 𝓝 x,0<h z ∧ actualFiniteProductToNormal (X z)∈D.U:=positive.and (Xt.eventually (mm.continuousAt.eventually (D.U.isOpen.mem_nhds (m0.symm ▸ base))))
  obtain ⟨enter,exhaust⟩:=the_physical_inverse_and_the_true_finite_product_chart_exhaust_all_old_section_events_in_arbitrarily_thin_original_positive_angular_windows_and_realize_every_positive_product_radius H.outside G (V (t,y)) u a t K L lc rec rad F B fC bC right half h hs.continuousAt hf root
  refine ⟨n,ap,small,h,h0,hs,?_,cy,good,root,?_,exhaust⟩
  · change actualPeriodLiftedFiniteProductEvent J κ s y D.e (X x)=V (t,y);rw [X0];exact at0
  · filter_upwards [good,enter] with z ok yes
    intro d
    obtain ⟨ex,flight,_⟩:=the_positive_finite_axis_product_event_is_the_literal_original_stationary_translate_of_the_same_normal_exponential_reader_after_each_actual_integer_time_period H J κ T S₀ y D step n (X z) ok.2 ok.1 d
    exact ⟨ex,flight,yes d⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_finite_mark_on_the_original_periodic_ordinary_axis_exhausts_its_entire_nearby_section_in_the_invariant_product_of_the_two_fixed_normal_legs_and_the_original_angular_screen

import C30RSeatEndsTheSamePeriodicOriginalFiniteOrdinaryMarkOwnsAnExhaustiveMaterialSectionInItsInvariantProductRadiusAndActualScreenAndEveryPositiveEventIsTheTrueIntegerTranslateOfItsFixedNormalFlightR3
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge GeodesicPath
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => ((ℝ×Ω)×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

/-- At every sufficiently small positive axial base of the same original
normal writer the actual finite event recovers its radial product and its
angular coordinate on a whole half-neighbourhood. The product used here
is r²; it is injective on positive radii, including as the height diverges. -/
theorem the_lifted_finite_axis_event_of_a_true_ordinary_Fermi_writer_has_a_left_read_of_the_radius_and_angle_on_its_positive_graph_at_all_sufficiently_small_axial_bases
 (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T t:ℝ)(y:C)
 (D:ActualNativeGaussianFermiWriter H J κ T y)(kp:0<κ)
 (price:ActualRegularLogGaussianPrice H V J κ t y)(axis:∀z,J 0 z=V z)
 (signed:∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J z.1 z.2∈H.outside↔0<z.1):
 let u:=(chartAt Ω y) y;let x:ℝ×Ω:=(0,u)
 ∃d>0,∀(s a:ℝ),a∈Ioo (0:ℝ) d→Real.log a/κ+s=t→
  ∀h:ℝ×Ω→ℝ,h x=a→ContinuousAt h x→
   let V₁:=fun z:ℝ×Ω=>actualPeriodLiftedFiniteProductEvent J κ s y D.e ((z.1^2,z.2),h (z.1^2,z.2))
   ∃N∈𝓝 x,(N∩(Ioi (0:ℝ)×ˢ(univ:Set Ω))).InjOn V₁:=by
 classical
 intro u x
 obtain ⟨U,uo,uz,us,v⟩:=the_fixed_joint_normal_exponential_of_the_chosen_periodic_arm_is_a_genuine_smooth_chart_and_is_pointwise_the_identity_on_both_signed_axes_including_their_angular_coordinates H J κ T y D
 let p:=fun a:ℝ=>materialFiniteNormalPoint a 0 u
 have p0:p 0=nativeArmOriginalCenter y:=by simp [p,materialFiniteNormalPoint,nativeArmOriginalCenter,u]
 have pc:Continuous p:=by dsimp only [p,materialFiniteNormalPoint];fun_prop
 obtain ⟨d,dp,small⟩:=Metric.mem_nhds_iff.mp (pc.continuousAt.eventually (uo.mem_nhds (p0.symm ▸ uz)))
 refine ⟨d,dp,?_⟩
 intro s a ad time h h0 hc V₁
 have pa:p a∈U:=small (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ad.1] using ad.2)
 have fixed:D.e (p a)=p a:=(v _ pa).2.2 (Or.inr (show materialFiniteNormalPoint a 0 u 1=0 from (materialFiniteNormalPoint_reads a 0 u).2.1))
 let f:=actualFiniteNormalToGaussian κ s ∘ D.e ∘ actualFiniteProductToNormal
 let b:=actualFiniteNormalToProduct ∘ D.e.symm ∘ actualFiniteGaussianToNormal κ s
 obtain ⟨f0,b0,fs,bs,left,_,_⟩:=the_change_from_the_actual_invariant_product_at_a_finite_positive_affine_axis_to_its_original_gaussian_clock_and_radius_is_a_two_sided_smooth_germ_preserving_the_exact_positive_half κ s a u kp ad.1 D.e D.U D.U.isOpen D.source (us pa) fixed (v _ pa).1 (v _ pa).2.1 (fun w hw=>(D.properties w hw).2.1)
 let K:=fun w:Z=>J w.1.1 (w.2,(chartAt Ω y).symm w.1.2)
 obtain ⟨_,_,_,L,_,_,back⟩:=the_genuine_original_finite_gaussian_inverse_at_this_mark_gives_a_two_sided_physical_event_reader_in_its_original_time_and_angle_and_detects_its_signed_radial_half H V J κ t y price axis signed
 have fbase:f (x,a)=(x,t):=by rw [←time];exact f0
 have ft:Tendsto f (𝓝 (x,a)) (𝓝 (x,t)):=fbase ▸ (show ContinuousAt f (x,a) from fs.continuousAt).tendsto
 have left':∀ᶠ z:Z in 𝓝 (x,a),b (L (K (f z)))=z:=by
   filter_upwards [ft.eventually back,left] with z Kf bf
   change L (K (f z))=f z at Kf
   change b (f z)=z at bf
   rwa [Kf]
 let r₂:=fun z:ℝ×Ω=>(z.1^2,z.2)
 have c₂:Continuous r₂:=(continuous_fst.pow 2).prodMk continuous_snd
 have zero:r₂ x=x:=by simp [x,r₂]
 let φ:=fun z:ℝ×Ω=>(r₂ z,h (r₂ z))
 have ct:ContinuousAt φ x:=c₂.continuousAt.prodMk ((show ContinuousAt h (r₂ x) from zero.symm ▸ hc).comp (f:=r₂) c₂.continuousAt)
 have atx:φ x=(x,a):=by change (r₂ x,h (r₂ x))=(x,a);rw [zero,h0]
 have phit:Tendsto φ (𝓝 x) (𝓝 (x,a)):=atx ▸ ct.tendsto
 let N:Set (ℝ×Ω):={z|b (L (V₁ z))=φ z}
 have n0:N∈𝓝 x:=phit.eventually left'
 refine ⟨N,n0,?_⟩
 intro z hz w hw eq
 have y1:b (L (V₁ z))=φ z:=hz.1
 have y2:b (L (V₁ w))=φ w:=hw.1
 have both:φ z=φ w:=y1.symm.trans ((congrArg (fun m=>b (L m)) eq).trans y2)
 have sq:z.1^2=w.1^2:=congrArg (fun m:Z=>m.1.1) both
 have rad:z.1=w.1:=by simpa only [Real.sqrt_sq (le_of_lt hz.2.1),Real.sqrt_sq (le_of_lt hw.2.1)] using congrArg Real.sqrt sq
 exact Prod.ext rad (congrArg (fun m:Z=>m.1.2) both)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_lifted_finite_axis_event_of_a_true_ordinary_Fermi_writer_has_a_left_read_of_the_radius_and_angle_on_its_positive_graph_at_all_sufficiently_small_axial_bases

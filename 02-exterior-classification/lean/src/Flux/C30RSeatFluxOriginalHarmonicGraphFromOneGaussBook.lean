import _native_ldh_flux_15.C30RSeatFluxOriginalChamberShift
import _native_ldh_flux_15.C30RSeatFluxOriginalOpticalGraphExactShift
import _native_ldh_flux_15.C30RSeatFluxParityGraph

/-! The original harmonic chart now supplies the actual optical graph of
the chosen final horizontal section for the outgoing scalar COMPARISON.
Its weak slope bound is the bound of the real transformed Killing covector
on that section. Every other entry is reconstructed from the same original
Gauss book, not supplied via a second graph or nominal shift. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford SwitchedFlux PairedGeometry SpinEnd Recovery ChartCovariance StationaryRicci StationaryRotation StationaryTransform
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    {Rmark:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D Rmark k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R:ℝ) (RD:D.cutRadius≤R) (RP:D.productRadius≤R) (y:SpaceModel) (hy:y∈k.target) (far:R<‖y‖)
    (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀ A:ℝ) (η:(x:M)→TVec x)
    (book:ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ (k.symm y) S₀ K₀ Ef X db β₀) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=k.symm y
    let e:=C.chart q
    let κ:=fun z=>(σ z).val
    let p:=κ q
    let T:=D.a⁻¹ • H.T p
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let n:=fun z=> -met (κ z) (η (κ z)) (D.a⁻¹ • H.T (κ z))
    let J:=originalSelectedHarmonicJacobian C k y
    let h:=C.metric q (e q)
    let g:=originalSelectedHarmonicMetric C k y
    let Q:=(originalSelectedHarmonicTriad C k y).transpose
    let H₀:=D.A.toPhysicalChart
    let z:=restTimeWrittenSlice τ y
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun a=>H₀.ernst ψ (restTimeWrittenSlice τ a)
    let U:=(1-knActualRawPhysicalMarkedErnst H D p)/2
    let L:=Real.sqrt (-H₀.metric z 0 0/Complex.normSq (actualWeakErnstU Er y))
    let γ:=restActualPhysicalOrbitMetric H₀.metric z
    let Jᵧ:SpaceModel→L[ℝ]E:=mfderiv NativeSpaceModel STModel (κ∘k.symm) y
    let bᵧ:=fun i:Ix3=>met p T (Jᵧ (endUnitAxis i))
    let V:=(-L⁻¹) • bᵧ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀z,met (κ z) (η (κ z)) (η (κ z))= -1) →
    (∀z,∀u:TangentSpace CutModel z,met (κ z) (η (κ z)) (mfderiv CutModel STModel κ z u)=0) →
    (∀z,0<n z) → S₀.n=n q →
    (∀i j,h i j=h j i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    0<L →
    (∀i j,L^2*g i j=γ i j-L^2*V i*V j) ∧
    ((∀i,|V i|≤A*‖D.sameADMMass⁻¹ • y‖^(-(2:ℝ)+1/24)) →
      ActualGraphOnMeasuredOpticalMetric γ g L S₀.n (Q *ᵥ X) A ‖D.sameADMMass⁻¹ • y‖) := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e κ p T met n J h g Q H₀ z ψ Er U L γ Jᵧ bᵧ V ss ec ei unit orth np nslot hs hp lp
  let b:=fun i:Ix3=>met p T (mfderiv NativeSpaceModel STModel (κ∘e.symm) (e q) (endUnitAxis i))
  obtain ⟨qpos,un,oldGram,x,oldDual,oldNorm,oldX⟩:=
    the_actual_chosen_Gauss_shift_is_the_original_metric_Killing_covector_and_has_the_same_true_normal_lapse_identity_in_its_own_source_room
      H D σ sec C θ q S₀ K₀ Ef X db β₀ η book ss ec ei unit orth np nslot hp
  let F:=fun a:SpaceModel=>e (k.symm a)
  let J₀:SpaceModel→L[ℝ]E:=mfderiv NativeSpaceModel STModel (κ∘e.symm) (e q)
  let Jf:=fderiv ℝ F y
  have qt:q∈e.source:=C.memSource q
  have kw:ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target:=mark.2.2.1
  have kwAt:ContMDiffAt NativeSpaceModel CutModel ∞ k.symm y:=(kw y hy).contMDiffAt (k.open_target.mem_nhds hy)
  have FAt:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ F y:=
    ((ec q qt).contMDiffAt (e.open_source.mem_nhds qt)).comp y kwAt
  have ks:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have eAt:ContMDiffAt NativeSpaceModel STModel ∞ (κ∘e.symm) (e q):=
    ks.contMDiffAt.comp (e q) ((ei (e q) (e.map_source qt)).contMDiffAt (e.open_target.mem_nhds (e.map_source qt)))
  have germ:(κ∘k.symm)=ᶠ[𝓝 y]((κ∘e.symm)∘F):=by
    filter_upwards [k.symm.continuousAt hy (e.open_source.mem_nhds qt)] with a ha
    change κ (k.symm a)=κ (e.symm (e (k.symm a)))
    rw [e.left_inv ha]
  have df:Jᵧ=J₀.comp Jf:=by
    change mfderiv NativeSpaceModel STModel (κ∘k.symm) y=_
    rw [germ.mfderiv_eq (I:=NativeSpaceModel) (I':=STModel),
      mfderiv_comp y (eAt.mdifferentiableAt (by simp)) (FAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] <;> rfl
  have row (i:Ix3):Jᵧ (endUnitAxis i)=∑j:Ix3,J j i • J₀ (endUnitAxis j):=by
    rw [df]
    change J₀ (Jf (endUnitAxis i))=∑j:Ix3,J j i • J₀ (endUnitAxis j)
    have s:=congrArg J₀ (sum_smul_endUnitAxis (Jf (endUnitAxis i)))
    rw [map_sum] at s
    simp only [map_smul] at s
    simpa only [J,originalSelectedHarmonicJacobian,Jf,F,q,e,actual_spatial_transfer_axis] using s.symm
  let B:E→L[ℝ](E→L[ℝ]ℝ):=met p
  let BT:E→L[ℝ]ℝ:=B T
  have bb:bᵧ=J.transpose *ᵥ b:=by
    funext i
    change BT (Jᵧ (endUnitAxis i))=∑j:Ix3,J j i*BT (J₀ (endUnitAxis j))
    calc
      _=BT (∑j:Ix3,J j i • J₀ (endUnitAxis j)):=congrArg BT (row i)
      _=∑j:Ix3,BT (J j i • J₀ (endUnitAxis j)):=map_sum BT _ _
      _=_:=by simp only [map_smul,smul_eq_mul]
  have gg:g=J.transpose*h*J:=rfl
  have oldB (i j:Ix3):B (J₀ (endUnitAxis i)) (J₀ (endUnitAxis j))=h i j:=(oldGram i j).symm
  have nativeGram (i j:Ix3):g i j=met p (Jᵧ (endUnitAxis i)) (Jᵧ (endUnitAxis j)):=by
    change g i j=B (Jᵧ (endUnitAxis i)) (Jᵧ (endUnitAxis j))
    rw [row i,row j,gg]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,map_add,map_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,oldB]
    ring
  have jac: J.det≠0:=the_actual_selected_metric_mark_has_nonsingular_jacobian_without_any_orientation_input H D mark C y hy ec ei
  obtain ⟨gs,gp⟩:=true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart h J hs hp jac
  let xᵧ:=actualSpinFrame g *ᵥ (Q *ᵥ X)
  obtain ⟨_,du,co,sz⟩:=the_same_original_Gauss_shift_in_the_true_harmonic_rechart_has_its_own_covector_and_squared_norm_without_any_orientation_assumption
    h g J hs hp gs gp (by rfl) x b X oldDual oldX
  change g *ᵥ xᵧ=J.transpose *ᵥ b at du
  change actualSpinCoframe g *ᵥ xᵧ=Q *ᵥ X at co
  change dot3 xᵧ (g *ᵥ xᵧ)=dot3 x (h *ᵥ x) at sz
  let d:=Complex.normSq U
  have dp:0<d:=Complex.normSq_pos.mpr un
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p
  have one:dt T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss (σ q)
  have orig:met p=knActualOriginalSectionTransformedMetricCLM (H.g p) T dt d:=by
    change knActualOriginalSectionTransformedMetricCLM (H.g p) T dt (Complex.normSq (chiAngle U (Real.pi/2)))=_
    rw [KNConverse.kn_sZero_actual_angle_uses_U]
  have oq:=kn_actual_the_same_original_harmonic_orbit_chart_reads_the_old_quotient_of_every_true_smooth_section_on_its_actual_tangent_columns_with_arbitrary_section_clock_and_all_time_on_the_same_ADM_tube
    H τ D σ sec R RD RP k cut y hy far ss kw
  have fOld:-(H.g p T T)= -H₀.metric z 0 0:=oq.1
  have matchEr:Er y=knActualRawPhysicalMarkedErnst H D p:=(mark.2.2.2 σ sec y hy).1
  have dmatch:Complex.normSq (actualWeakErnstU Er y)=d:=by
    change Complex.normSq ((1-Er y)/2)=Complex.normSq U
    rw [matchEr]
  have fOver:0< -H₀.metric z 0 0/d:=by
    change 0<Real.sqrt (-H₀.metric z 0 0/Complex.normSq (actualWeakErnstU Er y)) at lp
    rw [dmatch] at lp
    exact Real.sqrt_pos.mp lp
  have invFull (u v:E): met p T T=H.g p T T/d ∧
      -(met p T T)*met p u v+met p T u*met p T v= -(H.g p T T)*H.g p u v+H.g p T u*H.g p T v:=by
    rw [orig]
    exact the_original_stationary_rank_transform_preserves_the_entire_unreduced_Killing_quotient_in_both_true_slots
      (H.g p) T dt d (H.norm_original_g_is_symmetric_at_physical_tangents p) one dp.ne' qpos.ne' u v
  have lay:L^2= -(met p T T):=by
    change (Real.sqrt (-H₀.metric z 0 0/Complex.normSq (actualWeakErnstU Er y)))^2= _
    rw [dmatch,Real.sq_sqrt fOver.le,(invFull 0 0).1,←fOld,neg_div]
  have inverse(i j:Ix3):L^2*g i j+bᵧ i*bᵧ j=γ i j:=by
    rw [lay,nativeGram i j]
    exact ((invFull (Jᵧ (endUnitAxis i)) (Jᵧ (endUnitAxis j))).2).trans (oq.2 i j)
  let G:SpinRealMatrix:=fun i j=>g i j+V i*V j
  have mult(i j:Ix3):L^2*(V i*V j)=bᵧ i*bᵧ j:=by
    change L^2*((-L⁻¹*bᵧ i)*(-L⁻¹*bᵧ j))=_
    field_simp [lp.ne'] <;> ring
  have gamma:γ=L^2 • G:=by
    ext i j
    change γ i j=L^2*(g i j+V i*V j)
    rw [mul_add,mult i j,inverse i j]
  have gram(i j:Ix3):g i j=G i j-V i*V j:=by dsimp only [G];ring
  have dual:g *ᵥ xᵧ=(-L) • V:=by
    rw [du,←bb]
    funext i
    change bᵧ i=(-L)*(-L⁻¹*bᵧ i)
    field_simp [lp.ne'] <;> ring
  have norm:dot3 xᵧ (g *ᵥ xᵧ)=S₀.n^2-L^2:=by rw [sz,oldNorm,lay] <;> ring
  refine ⟨?_,fun rate=>?_⟩
  · intro i j
    have form := inverse i j
    rw [←mult i j] at form
    linarith only [form]
  · exact the_true_harmonic_shift_covector_and_lapse_produce_every_optical_graph_slot_from_only_the_actual_weak_slope_bound
      γ g G L S₀.n A ‖D.sameADMMass⁻¹ • y‖ V xᵧ (Q *ᵥ X) lp (nslot.symm ▸ np q) gamma gram dual norm co.symm rate

#print axioms the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
end
end EMClassification.Tod3.C30RSeatFlux

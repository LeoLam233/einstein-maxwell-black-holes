import _native_ldh_flux_15.C30RSeatFluxPhysicalInput

/-! The lapse is the unscaled limiting stationary metric's own square root,
not a supplied positive function, differentiability input, or assumed Ernst
square. At every sufficiently far point its square, first jet, positivity
and absolute normalization are consequences of one original ADM receipt. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux StationaryRicci
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
variable {M Surf:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Surf] [ChartedSpace SpaceModel Surf] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ Surf]

structure PhysicalCanonicalOriginalRim
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L μ:ℝ):Prop where
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (gC y) (Λ y) S.n X L ‖μ⁻¹ • y‖
  re:S.p=(actualWeakErnstP Er y).re
  first:S.a=(actualWeakErnstC Er Φ y).re
  second:S.j=(actualWeakErnstC Er Φ y).im
  shift:sq3 X-S.n^2= -((Λ y)^2)
  maxwell:let d:=fun f=>actualNativeFrameD gC f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=(-S.n) • S.E₁+cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:TV y=(actualSpinFrame (gC y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:ZV y=(actualSpinFrame (gC y)).mulVec (cross3 X S.c)




theorem original_physical_lapse_supplies_its_corrected_scalar_square_germ_and_own_derivative
    {V:Set SpaceTimeModel}(C:RestActualStationaryChart V)(ψ:SpaceTimeModel→ℝ)
    (τ:ℝ)(phase:ℂ)(unit:Complex.normSq phase=1)(x:SpaceModel):
    let F:=fun z=>C.ernst ψ (restTimeWrittenSlice τ z)
    let Z:=fun z=>phase*C.complexPotential (restTimeWrittenSlice τ z)
    let U:=actualWeakErnstU F
    let p:=actualWeakErnstP F
    let a:=actualWeakErnstC F Z
    let L:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (U z))
    let sqr:=fun z=>(p z).re^2+(-(p z).im)^2+(a z).re^2+(a z).im^2-1
    0<L x → DifferentiableAt ℝ F x → DifferentiableAt ℝ Z x →
    U x≠0 ∧ DifferentiableAt ℝ L x ∧ (fun s=>(L s)^2)=ᶠ[𝓝 x] sqr := by
  intro F Z U p a L sqr lx fd zd
  let g:=fun z=> -C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (U z)
  have gp:0<g x:=Real.sqrt_pos.mp lx
  have u0:U x≠0:=by
    intro zero
    change 0< -C.metric (restTimeWrittenSlice τ x) 0 0/Complex.normSq (U x) at gp
    simp [zero] at gp
  have us:U=(fun z=>(2:ℝ)⁻¹ • ((1:ℂ)-F z)):=by
    funext z;unfold U actualWeakErnstU
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
  have ud:DifferentiableAt ℝ U x:=by rw [us];exact (fd.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  obtain ⟨dr,di,da,dj⟩:=physical_original_nonzero_U_has_all_four_real_differentials F Z x fd zd u0
  have sd:DifferentiableAt ℝ sqr x:=((((dr.pow 2).add (di.pow 2)).add (da.pow 2)).add (dj.pow 2)).sub_const 1
  let Cq:=C.toActualChargePhase phase unit
  have ec:(fun z=>Cq.ernst ψ (restTimeWrittenSlice τ z))=F:=funext (fun z=>(rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C phase unit ψ _).2)
  have pc:(fun z=>Cq.complexPotential (restTimeWrittenSlice τ z))=Z:=funext (fun z=>(rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C phase unit ψ _).1)
  have val(z:SpaceModel)(nz:U z≠0):sqr z=g z:=by
    have eq:=actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse Cq ψ τ z
    try dsimp only at eq
    rw [ec,pc] at eq
    exact (eq nz).1
  have sp:0<sqr x:=(val x u0).symm ▸ gp
  have eq:L=ᶠ[𝓝 x] fun z=>Real.sqrt (sqr z):=by
    filter_upwards [ud.continuousAt.eventually_ne u0] with z nz
    change Real.sqrt (g z)=Real.sqrt (sqr z)
    rw [val z nz]
  have dL:DifferentiableAt ℝ L x:=(sd.sqrt sp.ne').congr_of_eventuallyEq eq
  refine ⟨u0,dL,?_⟩
  filter_upwards [eq,sd.continuousAt.eventually (Ioi_mem_nhds sp)] with z ez pos
  change (L z)^2=sqr z;rw [ez,Real.sq_sqrt (show 0≤sqr z from pos.le)]

theorem the_same_original_H_pays_the_true_Killing_lapse_square_jet_and_both_unscaled_scalar_fluxes
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)(TV ZV:SpaceModel→Tangent)
    (S:V→ActualPairSlot)(e X ν:V→V3)(v w:V→ℝ)(A:ℝ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (geom:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧ (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x))
    (w0:Tendsto (fun j=>(w j)^2) f (𝓝 0))(nrm:∀ᶠj in f,sq3 (ν j)=1):
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    let L:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU Er z))
    Tendsto (fun j=>(L (y j))^2 • g (y j)) f (𝓝 1) →
    Tendsto (fun j=>(v j)^2-L (y j)) f (𝓝 0) →
    (∀ᶠj in f,PhysicalCanonicalOriginalRim g TV ZV Er Φ L (S j) (e j) (X j) (y j) A μ) →
    (∀ᶠj in f,(S j).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
    Tendsto (fun j=>testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j)-
      (2:ℝ) • actualNativeFrameD g L (y j)) f (𝓝 0) ∧
    Tendsto (fun j=>dot3 (ν j) (testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j))-
      2*dot3 (ν j) (actualNativeFrameD g L (y j))) f (𝓝 0) := by
  intro μ C ψ Er Φ L conf v0 raw
  let r₀:=max O.cutRadius 0+1
  have rr:O.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rp:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have ratio:Tendsto (fun j=>L (y j)/‖y j‖) f (𝓝 μ⁻¹):=
    (actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime H τ O mp r₀ rr rp y far).1
  have Lpos:∀ᶠj in f,0<L (y j):=by
    filter_upwards [ratio.eventually_const_lt (show 0<μ⁻¹ from inv_pos.mpr mp),far.eventually_gt_atTop 0] with j price pos
    simpa only [zero_mul] using (lt_div_iff₀ pos).mp price
  obtain ⟨T,_,_,_,diff⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ O
  have all:∀ᶠj in f,DifferentiableAt ℝ L (y j) ∧
      (fun z=>(L z)^2)=ᶠ[𝓝 (y j)] fun z=>(actualWeakErnstP Er z).re^2+(-(actualWeakErnstP Er z).im)^2+
        (actualWeakErnstC Er Φ z).re^2+(actualWeakErnstC Er Φ z).im^2-1:=by
    filter_upwards [Lpos,far.eventually_gt_atTop T] with j l x
    obtain ⟨ed,fd,_⟩:=diff (y j) x
    exact (original_physical_lapse_supplies_its_corrected_scalar_square_germ_and_own_derivative C ψ τ phase unit (y j) l ed (fd.const_mul phase)).2
  have gg:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧
      (∀t:Tangent,t≠0→0<spinPhysicalQuadratic (g (y j)) t) ∧ 0<L (y j) ∧ DifferentiableAt ℝ L (y j):=by
    filter_upwards [geom,all,Lpos] with j gj aa pp
    exact ⟨gj.1,gj.2,pp,aa.1⟩
  apply physical_original_H_ADM_and_the_paper_signed_graph_pay_both_scalar_rim_limits H τ O mp phase unit y g TV ZV S e X ν L v w A far gg conf v0 w0 nrm
  filter_upwards [raw,all] with j j0 aa
  exact ⟨j0.graph,j0.re,j0.first,j0.second,aa.2,j0.shift,j0.maxwell,j0.Ereal,j0.Zreal⟩

#print axioms original_physical_lapse_supplies_its_corrected_scalar_square_germ_and_own_derivative
#print axioms the_same_original_H_pays_the_true_Killing_lapse_square_jet_and_both_unscaled_scalar_fluxes
end
end EMClassification.Tod3.C30RSeatFlux

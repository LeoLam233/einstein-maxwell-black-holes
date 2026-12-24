import C30RSeatSpin.OriginalADMGrowth
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt
/-! A literal growing spinor rather than a chosen positive trial amplitude.
The native raw lapse need only be regular and nonzero on the original
exterior; neither a global extension nor a globally supplied spinor is
assumed. This theorem only assumes the spin lift at the stage where it
is needed, and does not assert it from local cap data. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open SpinClifford.ActualC30RMarkedSpinLift
open scoped Topology ContDiff Manifold
noncomputable section
variable {P S:Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

theorem actual_mass_tail_has_a_smooth_positive_cartesian_extension
    (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) :
    ∃(ell:SpaceModel→ℝ)(T:ℝ),0<T ∧ ContDiff ℝ ∞ ell ∧ (∀y,0<ell y) ∧
      ∀y:SpaceModel,T≤‖y‖ → ell=ᶠ[𝓝 y] trueOuterErnstLapse H τ O := by
  obtain ⟨R,_,physical⟩:=original_nonzero_positive_ernst_tail H τ O mp
  let L:=trueOuterErnstLapse H τ O
  let s:=max R 1+1
  have rs:R<s:=(le_max_left _ _).trans_lt (lt_add_one _)
  have sp:1<s:=(le_max_right _ _).trans_lt (lt_add_one _)
  let cut:=actualGrowingEndCoordinateCutoff s
  let ell:=fun y=>Real.exp (cut y*Real.log (L y))
  have cs:ContDiff ℝ ∞ cut:=actualGrowingEndCoordinateCutoff_smooth s
  have tail (y:SpaceModel) (hy:s+2≤‖y‖) : ell=ᶠ[𝓝 y] L:=by
    have sq:s^2+1<‖y‖^2:=by
      have hsq: (s+2)^2≤‖y‖^2:=pow_le_pow_left₀ (by linarith only [sp]) hy 2
      nlinarith only [hsq,sp]
    have c:cut=ᶠ[𝓝 y](fun _=>1):=actualGrowingEndCoordinateCutoff_far_germ sq
    have near:∀ᶠz in 𝓝 y,R<‖z‖:=continuous_norm.continuousAt (Ioi_mem_nhds (by linarith only [rs,hy]))
    filter_upwards [c,near] with z cz rz
    exact show Real.exp (cut z*Real.log (L z))=L z by rw [cz,one_mul,Real.exp_log (physical _ rz.le).1]
  refine ⟨ell,s+2,by linarith only [sp],?_,fun _=>Real.exp_pos _,tail⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases early:‖y‖<s
  · have G:ell=ᶠ[𝓝 y](fun _=>1):=by
      filter_upwards [continuous_norm.continuousAt (Iio_mem_nhds early)] with z hz
      have cut0:cut z=0:=actualGrowingEndCoordinateCutoff_zero s z (show ‖z‖<s from hz).le
      change Real.exp (cut z*Real.log (L z))=1
      rw [cut0,zero_mul,Real.exp_zero]
    exact contDiffAt_const.congr_of_eventuallyEq G
  · obtain ⟨pos,sm⟩:=physical y (rs.le.trans (le_of_not_gt early))
    have logC:ContDiffAt ℝ ∞ (fun z=>Real.log (L z)) y:=(Real.contDiffAt_log.mpr pos.ne').comp y sm
    exact Real.contDiff_exp.contDiffAt.comp y (cs.contDiffAt.mul logC)

variable {Y I:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [Fintype I]

theorem the_true_original_positive_mass_builds_the_marked_growing_spinor_and_its_physical_Dirac_germ
    (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) (D:ActualSpinEndHeightCover Y I) (A:ActualSpatialMetricAtlas Y)
    (F:ActualC30RMarkedSpinLift A) (i:I) (p:Y) (σ:ℝ) (hs:σ=1 ∨ σ= -1)
    (T:D.tail i⊆(A.chart p).source)
    (smooth:∀q w,ContDiffOn ℝ ∞ (A.transition q w) (A.spinOverlap q w))
    (sym:∀y∈(A.chart p).target,∀a b,A.metric p y a b=A.metric p y b a)
    (pos:∀y∈(A.chart p).target,∀v:Tangent,v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v)
    (mark:∀y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y](fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z)))
    (R:ℝ) (reg:∀y:SpaceModel,R≤‖y‖ → y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖) :
    let L:=trueOuterErnstLapse H τ O
    ∃ (ψ:∀x,F.PhysicalFiber x) (B:ℝ),F.SmoothSection ψ ∧ F.sectionSupport ψ⊆D.tail i ∧
      (∀y:SpaceModel,B≤‖y‖ →
        markedSpinWrittenUnoriented F ψ p σ=ᶠ[𝓝 y] actualNativeGrowingSpin L ∧
        F.squaredNorm (ψ ((A.chart p).symm y))=(L y)^2 ∧
        F.squaredNorm (F.physicalDirac ψ ((A.chart p).symm y))=
          sqSpin (actualNativeCovariantDirac (A.metric p) (actualNativeGrowingSpin L) y)) ∧
      (∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r) →
        Tendsto (fun r=>Real.sqrt (F.squaredNorm (ψ ((A.chart p).symm (z r))))/r) atTop (𝓝 O.sameADMMass⁻¹)) := by
  intro L
  obtain ⟨ℓ,T₀,Tp,cs,ep,same⟩:=actual_mass_tail_has_a_smooth_positive_cartesian_extension H τ O mp
  let U:=max (max R T₀) (Real.exp 2)+1
  have ur:R<U:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have ut:T₀<U:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have ue:Real.exp 2<U:=(le_max_right _ _).trans_lt (lt_add_one _)
  have up:0<U:=(Real.exp_pos 2).trans ue
  have restricted (y:SpaceModel) (hi:U≤‖y‖) : y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      1<D.depth i ((A.chart p).symm y):=by
    obtain ⟨tar,tai,depth⟩:=reg y (ur.le.trans hi)
    have lo:=Real.log_lt_log (Real.exp_pos 2) (ue.trans_le hi)
    rw [Real.log_exp] at lo
    exact ⟨tar,tai,by rw [depth];linarith only [lo]⟩
  let ψ:=F.testInsertedFromRealChart p (fun y=>nativeSpinQAction (actualSpinSignQuaternion σ)
    (actualNativeGrowingSpinCut (actualGrowingEndCoordinateCutoff U) ℓ y))
  obtain ⟨smoothψ,support,grow⟩:=F.actual_original_growing_seed_on_same_marked_bundle D i p σ U hs ℓ cs.contDiffOn smooth T restricted
  let B:=U+2
  have give (y:SpaceModel) (hy:B≤‖y‖):
      markedSpinWrittenUnoriented F ψ p σ=ᶠ[𝓝 y] actualNativeGrowingSpin L ∧
        F.squaredNorm (ψ ((A.chart p).symm y))=(L y)^2 ∧
        F.squaredNorm (F.physicalDirac ψ ((A.chart p).symm y))=
          sqSpin (actualNativeCovariantDirac (A.metric p) (actualNativeGrowingSpin L) y) := by
    have u:U≤‖y‖:=by dsimp [B] at hy;linarith only [hy]
    have sq:U^2+1<‖y‖^2:=by
      have hsq:B^2≤‖y‖^2:=pow_le_pow_left₀ (by dsimp [B];linarith only [up]) hy 2
      dsimp [B] at hsq;nlinarith only [hsq,up]
    have yg:=restricted y u
    have t:markedSpinWrittenUnoriented F ψ p σ=ᶠ[𝓝 y] actualNativeGrowingSpin L:=
      (grow y yg.1 sq).trans ((same y (ut.le.trans u)).mono (fun z eq=>congrArg (fun a:ℝ=>(a:ℂ) • actualNativeDistinguishedUnitSpin) eq))
    obtain ⟨dir,norm⟩:=actual_marked_growing_seed_dirac_same_conformal_germ F ψ smoothψ p y yg.1 σ hs sym pos (mark y yg.1) smooth L t
    exact ⟨t,norm,dir⟩
  refine ⟨ψ,B,smoothψ,support,give,?_⟩
  intro z rad
  have far:Tendsto (fun r=>‖z r‖) atTop atTop:=tendsto_id.congr' (rad.mono (fun r h=>h.symm))
  apply (original_measured_lapse_calibration H τ O mp z far).congr'
  filter_upwards [rad,far.eventually_ge_atTop B] with r eq hi
  obtain ⟨_,squared,_⟩:=give (z r) hi
  have posL:0<L (z r):=by
    have m:=same (z r) (ut.le.trans (show U≤‖z r‖ by dsimp [B] at hi;linarith only [hi]))
    change 0<trueOuterErnstLapse H τ O (z r)
    rw [←m.eq_of_nhds];exact ep _
  rw [squared,Real.sqrt_sq posL.le,eq]

#print axioms actual_mass_tail_has_a_smooth_positive_cartesian_extension
#print axioms the_true_original_positive_mass_builds_the_marked_growing_spinor_and_its_physical_Dirac_germ
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
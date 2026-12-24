import integration_tod3.SpinActualMarkedGrowingSeedConstruction
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt
import integration_tod3.SpinActualGrowingSeedWeightedProduction
import integration_tod3.SpinActualNativeOpenGrowingPrice
import integration_tod3.SpinActualGrowingRimPhysicalLimit

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic
open ActualC30RMarkedSpinLift
open scoped Topology ContDiff BigOperators Manifold NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8150000
variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_true_native_cutoff_growing_spinor_has_the_required_weighted_source_and_exact_asymptotic_physical_trace_from_the_same_original_metric_jet
    (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A) (B:ActualSpinBorelPartition A)
    (p:M) (i:I) (σ R:ℝ) (sign:σ=1 ∨ σ= -1) (Λ:SpaceModel→ℝ)
    (Ls:ContDiffOn ℝ ∞ Λ (A.chart p).target) (Lp:∀y∈(A.chart p).target,0<Λ y)
    (sy:∀y∈(A.chart p).target,∀a b,A.metric p y a b=A.metric p y b a)
    (po:∀y∈(A.chart p).target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (mark:∀y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z))
    (sm:∀j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (T:D.tail i⊆(A.chart p).source)
    (outer:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ 1<D.depth i ((A.chart p).symm y))
    (deep:∀ᶠ x in D.markedEndFilter i,R^2+1<‖(A.chart p) x‖^2)
    (matrix:Tendsto (fun x a b=>nativeSpinConformalMetric (A.metric p) Λ (A.chart p x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (k C V:ℝ) (kp:0<k) (c0:0≤C)
    (geometry:∀ᶠ x in D.markedEndFilter i,
      (Λ (A.chart p x))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric (A.metric p) Λ) (A.chart p x)≤C*Real.exp (-k*D.height x))
    (endVol:∀ (j:I) (n:ℕ),A.volume {x:M|x∈D.tail j ∧ D.depth j x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V):
    let ψ:=F.testInsertedFromRealChart p (fun y=>nativeSpinQAction (actualSpinSignQuaternion σ)
      (actualNativeGrowingSpinCut (actualGrowingEndCoordinateCutoff R) Λ y))
    F.SmoothSection ψ ∧ F.sectionSupport ψ⊆D.tail i ∧
      MemLp (B.readHilbert F (F.physicalDirac ψ)) 2 (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)) ∧
      (∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ (A.chart p x))^2) ∧
      ∃u>0,∀ᶠ x in D.markedEndFilter i,Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))≤u*Real.exp (-k*D.height x) := by
  classical
  intro ψ
  obtain ⟨S,support,germ⟩:=actual_original_growing_seed_on_same_marked_bundle D F i p σ R sign Λ Ls sm T outer
  have endIn:∀ᶠ x in D.markedEndFilter i,x∈D.tail i:=(D.eventually_on_same_marked_end i _).2 ⟨0,fun _ hx _=>hx⟩
  let Ω:=(A.chart p).target
  let y:M→Ω:=fun x=>if h:(A.chart p) x∈Ω then ⟨(A.chart p) x,h⟩ else ⟨(A.chart p) p,(A.chart p).map_source (A.memSource p)⟩
  have yy:∀ᶠ x in D.markedEndFilter i,(y x).val=(A.chart p) x:=endIn.mono (fun x hx=>by
    unfold y
    split
    · rfl
    · rename_i w; exact (w ((A.chart p).map_source (T hx))).elim)
  let h:=A.metric p
  let g:=nativeSpinConformalMetric h Λ
  have near:Tendsto (fun x a b=>g (y x).val a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots):=
    matrix.congr' (yy.mono (fun _ eq=>congrArg g eq.symm))
  have jet:=actual_native_open_growing_Dirac_is_same_conformal_metric_jet Ω (A.chart p).open_target h Λ (fun _=>1) y
    (A.metricSmooth p) Ls sy po Lp near (fun x=>actualNativeMetricAxisJetCost g (y x).val)
    (Eventually.of_forall (fun _=>le_rfl)) (Eventually.of_forall (fun _=>Eventually.of_forall (fun _=>rfl)))
  obtain ⟨J,Jp,Jb⟩:=jet
  have funEq:actualNativeGrowingSpinCut (fun _=>1) Λ=actualNativeGrowingSpin Λ:=by
    funext z; simp only [actualNativeGrowingSpinCut,Complex.ofReal_one,one_smul]
  have z:∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ (A.chart p x))^2 ∧
      Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))≤J*C*Real.exp (-k*D.height x):=by
    filter_upwards [endIn,deep,yy,Jb,geometry] with x hx hd Y Bx Hx
    have xt:=(A.chart p).map_source (T hx)
    have reads:=actual_marked_growing_seed_dirac_same_conformal_germ F ψ S p ((A.chart p) x) xt σ sign sy po (mark _ xt) sm Λ (germ _ xt hd)
    dsimp only at reads
    rw [(A.chart p).left_inv (T hx)] at reads
    refine ⟨reads.2,?_⟩
    have cost:=Bx.2
    rw [Y,funEq] at cost
    rw [reads.1]
    exact cost.trans (by change J*(_*_)≤_;rw [mul_assoc];exact mul_le_mul_of_nonneg_left Hx Jp.le)
  have high:∀ᶠ x in D.markedEndFilter i,2≤D.depth i x:=(D.eventually_on_same_marked_end i _).2 ⟨2,fun _ _ hx=>hx⟩
  have compare:= (D.eventually_on_same_marked_end i _).1 (z.and high)
  obtain ⟨S₁,hs⟩:=compare
  let u:=J*C+1
  have un:0<u:=by dsimp [u];positivity
  have leu:J*C≤u:=by dsimp [u];linarith
  have step (x:M) (xt:x∈D.tail i) (late: max 2 S₁<D.height x):S₁≤D.depth i x:=by
    have prof:=D.height_on_end i xt
    have st:=D.depthNonnegative i x xt
    have ub:actualSpinDepthProfile (D.depth i x)≤D.depth i x:=by
      unfold actualSpinDepthProfile
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (D.depth i x-1)) st
    exact (le_max_right (2:ℝ) S₁).trans (late.le.trans (prof.le.trans ub))
  refine ⟨S,support,D.actual_growing_same_section_dirac_inverse_weight F B ψ S i support sm k (max 2 S₁) u kp (le_max_left _ _) un.le ?_ V endVol,z.mono (fun _ hh=>hh.1),u,un,?_⟩
  · intro x xt late
    exact ((hs x xt (step x xt late)).1.2).trans (mul_le_mul_of_nonneg_right leu (Real.exp_pos _).le)
  · exact z.mono (fun _ hh=>hh.2.trans (mul_le_mul_of_nonneg_right leu (Real.exp_pos _).le))

#print axioms actual_spin_the_true_native_cutoff_growing_spinor_has_the_required_weighted_source_and_exact_asymptotic_physical_trace_from_the_same_original_metric_jet
end
end EMClassification.Tod3.SpinEnd
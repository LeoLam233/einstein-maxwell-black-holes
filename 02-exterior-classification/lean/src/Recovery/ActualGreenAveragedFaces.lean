import integration_tod3.RecoveryActualGreenPackedShells
import integration_tod3.RecoveryActualGreenShellLimit

/-! Resolve the weak Green balance into the physical radial averages
at each shell, including its exact outer/inner sign. The geometry
and the volume test are the same ones used by the local equations. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
namespace ActualMPSpherePacking
variable {I : Type*}

def averagedFace (B : ActualMPSpherePacking I) (J : Ix3→SpaceModel→ℝ) (i : Option I) : ℝ :=
  ∫ ang : GraphUnitSphere,
    actualMPRadialAverage (B.lo i) (B.hi i) (fun r=>actualMPNormalSphereRead J (B.location i) r ang)
    ∂(volume : Measure SpaceModel).toSphere

def exactFace (B : ActualMPSpherePacking I) (J : Ix3→SpaceModel→ℝ) (i : Option I) : ℝ :=
  ∫ ang : GraphUnitSphere,
    actualMPNormalSphereRead J (B.location i) (B.lo i) ang ∂(volume : Measure SpaceModel).toSphere

theorem radialTestDifferentiable (B : ActualMPSpherePacking I) (i : Option I) (r : ℝ) :
    DifferentiableAt ℝ (B.radialTest i) r := by
  cases i with
  | some j => exact (actual_MP_rise_smooth _ _).differentiable (by simp) r
  | none =>
    exact (differentiableAt_const (1:ℝ)).sub ((actual_MP_rise_smooth _ _).differentiable (by simp) r)

theorem outerRadialTestDeriv (B : ActualMPSpherePacking I) (r : ℝ) :
    deriv (B.radialTest none) r= -deriv (actualMPRadialRise B.outerLo B.outerHi) r := by
  have df := ((actual_MP_rise_smooth B.outerLo B.outerHi).differentiable (by simp) r).hasDerivAt
  have H := ((hasDerivAt_const r (1:ℝ)).sub df).deriv
  change deriv (B.radialTest none) r=0-deriv (actualMPRadialRise B.outerLo B.outerHi) r at H
  rw [H,zero_sub]

theorem actual_written_face_average_from_cutoff
    (B : ActualMPSpherePacking I) (J : Ix3→SpaceModel→ℝ) (i : Option I)
    (Ig : Integrable (actualMPCurrentTest J (B.χ i)) volume) :
    (∫ x,actualMPCurrentTest J (B.χ i) x)=
      (if i=none then -B.averagedFace J i else B.averagedFace J i) := by
  have H := actual_MP_polar_radial_flux_test J (B.location i) (B.radialTest i)
    (fun r _=>B.radialTestDifferentiable i r) Ig
  cases i with
  | some j =>
    rw [ite_eq_right (by simp)]
    exact H
  | none =>
    change (∫ x,actualMPCurrentTest J (B.χ none) x)=_ at H
    rw [ite_eq_left rfl,H]
    unfold averagedFace actualMPRadialAverage
    simp only [outerRadialTestDeriv,neg_mul,integral_neg,lo,hi]

theorem actual_written_averaged_faces_balance [Fintype I]
    (B : ActualMPSpherePacking I) (G V : SpaceModel→ℝ)
    (G2 : ContDiffOn ℝ 2 G B.Ω) (V2 : ContDiffOn ℝ 2 V B.Ω)
    (ΔG : ∀ x∈B.Ω,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∈B.Ω,actualMPWrittenLaplacian V x=0) :
    B.averagedFace (actualMPWrittenGreenCurrent G V) none=
      ∑ i : I,B.averagedFace (actualMPWrittenGreenCurrent G V) (some i) := by
  let J := actualMPWrittenGreenCurrent G V
  have O : IsOpen B.Ω := (finite_range B.center).isClosed.isOpen_compl
  have JC (i : Ix3) : ContinuousOn (J i) B.Ω := by
    intro x hx
    exact (actual_MP_written_Green_current_local_C1 G V x
      ((G2 x hx).contDiffAt (O.mem_nhds hx)) ((V2 x hx).contDiffAt (O.mem_nhds hx))
      i).continuousAt.continuousWithinAt
  have In (i : Option I) : Integrable (actualMPCurrentTest J (B.χ i)) volume :=
    actual_MP_local_gradient_test_integrable B.Ω (B.shell i) O (B.shellCompact i)
      (B.shellInside i) J (B.χ i) ((B.smooth i).of_le (by simp)) JC (B.zeroJetOutside i)
  have h := B.true_weak_Green_flux_balance G V G2 V2 ΔG ΔV
  change (∑ i : Option I,∫ x,actualMPCurrentTest J (B.χ i) x)=0 at h
  simp only [(fun i=>actual_written_face_average_from_cutoff B J i (In i))] at h
  rw [Fintype.sum_option] at h
  simp only [Option.some_ne_none,ite_false,ite_true] at h
  change B.averagedFace J none=∑ i : I,B.averagedFace J (some i)
  linarith only [h]

theorem physical_normal_face_continuousOn (B : ActualMPSpherePacking I)
    (J : Ix3→SpaceModel→ℝ) (JC : ∀ j,ContinuousOn (J j) B.Ω) (i : Option I) :
    ContinuousOn (fun p : ℝ×GraphUnitSphere=>actualMPNormalSphereRead J (B.location i) p.1 p.2)
      (Icc (B.lo i) (B.hi i) ×ˢ univ) := by
  let U := Icc (B.lo i) (B.hi i) ×ˢ (univ : Set GraphUnitSphere)
  let f := fun p : ℝ×GraphUnitSphere=>actualMPGreenSpherePoint (B.location i) p.1 p.2
  have fc : Continuous f :=
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have fU : MapsTo f U B.Ω := by
    intro p hp
    apply B.shellInside i
    change ‖f p-B.location i‖∈Icc (B.lo i) (B.hi i)
    rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_nonneg ((B.loPos i).le.trans hp.1.1)]
    exact hp.1
  let q := fun j (p : ℝ×GraphUnitSphere)=>J j (f p)*p.2.val j
  have qc (j : Ix3) : ContinuousOn (q j) U := by
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) j
    exact ((JC j).comp fc.continuousOn fU).mul
      (L.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  have Q (P : Finset Ix3) : ContinuousOn (fun p=>∑ j∈P,q j p) U := by
    classical
    induction P using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using (show ContinuousOn (fun _ : ℝ×GraphUnitSphere=>(0:ℝ)) U
        from continuousOn_const)
    | @insert j P hj ih =>
      have W := (qc j).add ih
      change ContinuousOn (fun p=>q j p+∑ k∈P,q k p) U at W
      simpa only [Finset.sum_insert hj] using W
  exact (continuous_fst.pow 2).continuousOn.mul (Q Finset.univ)

#print axioms actual_written_face_average_from_cutoff
#print axioms actual_written_averaged_faces_balance
#print axioms physical_normal_face_continuousOn
end ActualMPSpherePacking
end
end EMClassification.Tod3.Recovery

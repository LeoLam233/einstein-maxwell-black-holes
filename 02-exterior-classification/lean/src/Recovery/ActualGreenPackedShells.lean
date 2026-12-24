import integration_tod3.RecoveryActualGreenSphereSteps
import integration_tod3.RecoveryActualGreenCutoffBalance

/-! Actual finite C30R spherical shells: one far test sphere and one
small excluded sphere at each genuine center (including the tested
point). The disjoint annuli give the complete compact cutoff and
its individual derivative supports in the real punctured domain. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualMPSpherePacking (I : Type*) where
  center : I→SpaceModel
  outerCenter : SpaceModel
  outerLo : ℝ
  outerHi : ℝ
  innerLo : I→ℝ
  innerHi : I→ℝ
  outerLoPos : 0 < outerLo
  outerGap : outerLo < outerHi
  innerLoPos : ∀ i,0 < innerLo i
  innerGap : ∀ i,innerLo i < innerHi i
  inside : ∀ i,dist (center i) outerCenter+innerHi i < outerLo
  pair : ∀ i j,i≠j→innerHi i+innerHi j < dist (center i) (center j)

namespace ActualMPSpherePacking
variable {I : Type*}

def location (B : ActualMPSpherePacking I) : Option I→SpaceModel
  | none => B.outerCenter
  | some i => B.center i

def lo (B : ActualMPSpherePacking I) : Option I→ℝ
  | none => B.outerLo
  | some i => B.innerLo i

def hi (B : ActualMPSpherePacking I) : Option I→ℝ
  | none => B.outerHi
  | some i => B.innerHi i

def radialTest (B : ActualMPSpherePacking I) : Option I→ℝ→ℝ
  | none => fun r=>1-actualMPRadialRise B.outerLo B.outerHi r
  | some i => actualMPRadialRise (B.innerLo i) (B.innerHi i)

def χ (B : ActualMPSpherePacking I) (i : Option I) : SpaceModel→ℝ :=
  actualMPDistanceCutoff (B.location i) (B.radialTest i)

def shell (B : ActualMPSpherePacking I) (i : Option I) : Set SpaceModel :=
  {x | ‖x-B.location i‖∈Icc (B.lo i) (B.hi i)}

abbrev Ω (B : ActualMPSpherePacking I) : Set SpaceModel := (range B.center)ᶜ

theorem loPos (B : ActualMPSpherePacking I) (i : Option I) : 0 < B.lo i := by
  cases i <;> first | exact B.outerLoPos | exact B.innerLoPos _

theorem cutGap (B : ActualMPSpherePacking I) (i : Option I) : B.lo i < B.hi i := by
  cases i <;> first | exact B.outerGap | exact B.innerGap _

theorem smooth (B : ActualMPSpherePacking I) (i : Option I) : ContDiff ℝ ∞ (B.χ i) := by
  cases i with
  | some j => exact actual_MP_distance_rise_smooth (B.center j) _ _ (B.innerLoPos j) (B.innerGap j)
  | none =>
    exact contDiff_const.sub (actual_MP_distance_rise_smooth B.outerCenter _ _ B.outerLoPos B.outerGap)

theorem zeroJetOutside (B : ActualMPSpherePacking I) (i : Option I) (x : SpaceModel)
    (h : x∉B.shell i) : fderiv ℝ (B.χ i) x=0 := by
  cases i with
  | some j =>
    exact actual_MP_distance_rise_fderiv_off_closed_shell (B.center j) x _ _ (B.innerLoPos j) (B.innerGap j) h
  | none =>
    let c := actualMPDistanceCutoff B.outerCenter (actualMPRadialRise B.outerLo B.outerHi)
    have D := (actual_MP_distance_rise_smooth B.outerCenter _ _ B.outerLoPos B.outerGap).differentiable (by simp) x
    have F := ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub D.hasFDerivAt).fderiv
    change fderiv ℝ (B.χ none) x=_ at F
    rw [F,actual_MP_distance_rise_fderiv_off_closed_shell B.outerCenter x _ _ B.outerLoPos B.outerGap h,sub_zero]

theorem shellCompact (B : ActualMPSpherePacking I) (i : Option I) : IsCompact (B.shell i) := by
  apply (isCompact_closedBall (B.location i) (B.hi i)).of_isClosed_subset
  · exact isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  · intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.2

theorem shellInside (B : ActualMPSpherePacking I) (i : Option I) : B.shell i⊆B.Ω := by
  rintro x hx ⟨j,rfl⟩
  cases i with
  | none =>
    have s : B.outerLo≤‖B.center j-B.outerCenter‖ := hx.1
    have h := B.inside j
    have p := (B.innerLoPos j).trans (B.innerGap j)
    rw [dist_eq_norm] at h
    linarith only [s,h,p]
  | some i =>
    by_cases q : i=j
    · subst j
      have s : B.innerLo i≤‖B.center i-B.center i‖ := hx.1
      rw [sub_self,norm_zero] at s
      exact (B.innerLoPos i).not_ge s
    · have s : ‖B.center j-B.center i‖≤B.innerHi i := hx.2
      have h := B.pair i j q
      have p := (B.innerLoPos j).trans (B.innerGap j)
      rw [dist_comm,dist_eq_norm] at h
      linarith only [s,h,p]

theorem otherFactorOne (B : ActualMPSpherePacking I) {i j : Option I} (neq : j≠i)
    (x : SpaceModel) (hx : x∈B.shell i) : B.χ j x=1 := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (neq rfl)
    | some j =>
      have w : B.outerLo≤dist x B.outerCenter := by rw [dist_eq_norm]; exact hx.1
      have a := B.inside j
      have t := dist_triangle x (B.center j) B.outerCenter
      exact actual_MP_rise_one _ _ _ (B.innerGap j) (by
        rw [←dist_eq_norm]
        change B.innerHi j≤dist x (B.center j)
        linarith only [w,a,t])
  | some i =>
    have w : dist x (B.center i)≤B.innerHi i := by rw [dist_eq_norm]; exact hx.2
    cases j with
    | none =>
      have h := B.inside i
      have t := dist_triangle x (B.center i) B.outerCenter
      change 1-actualMPRadialRise _ _ ‖x-B.outerCenter‖=1
      rw [actual_MP_rise_zero _ _ _ B.outerGap (by rw [←dist_eq_norm]; linarith only [w,h,t]),sub_zero]
    | some j =>
      have ne : i≠j := fun h=>neq (congrArg some h.symm)
      have h := B.pair i j ne
      have t := dist_triangle (B.center i) x (B.center j)
      rw [dist_comm (B.center i) x] at t
      exact actual_MP_rise_one _ _ _ (B.innerGap j) (by
        rw [←dist_eq_norm]
        change B.innerHi j≤dist x (B.center j)
        linarith only [w,h,t])

variable [Fintype I]

def combined (B : ActualMPSpherePacking I) (x : SpaceModel) : ℝ :=
  ∏ i : Option I,B.χ i x

theorem exact_cutoff_support (B : ActualMPSpherePacking I) :
    HasCompactSupport B.combined ∧ tsupport B.combined⊆B.Ω := by
  classical
  have radius : tsupport B.combined⊆closedBall B.outerCenter B.outerHi := by
    apply closure_minimal _ isClosed_closedBall
    intro x h
    by_contra e
    have w : B.outerHi≤‖x-B.outerCenter‖ := (not_le.mp (by simpa only [mem_closedBall,dist_eq_norm] using e)).le
    have Z : B.χ none x=0 := by
      change 1-actualMPRadialRise _ _ ‖x-B.outerCenter‖=0
      rw [actual_MP_rise_one _ _ _ B.outerGap w,sub_self]
    exact h (Finset.prod_eq_zero (Finset.mem_univ none) Z)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) radius,?_⟩
  rintro x h ⟨i,rfl⟩
  have O : ∀ᶠ y : SpaceModel in 𝓝 (B.center i),y∈ball (B.center i) (B.innerLo i) :=
    ball_mem_nhds _ (B.innerLoPos i)
  have Z : B.combined=ᶠ[𝓝 (B.center i)](fun _=> (0:ℝ)) := O.mono (fun y hy=>by
    have e : ‖y-B.center i‖≤B.innerLo i := by
      rw [mem_ball,dist_eq_norm] at hy
      exact hy.le
    exact Finset.prod_eq_zero (Finset.mem_univ (some i))
      (actual_MP_rise_zero _ _ _ (B.innerGap i) e))
  exact (notMem_tsupport_iff_eventuallyEq.2 Z) h

theorem true_weak_Green_flux_balance (B : ActualMPSpherePacking I)
    (G V : SpaceModel→ℝ) (G2 : ContDiffOn ℝ 2 G B.Ω) (V2 : ContDiffOn ℝ 2 V B.Ω)
    (ΔG : ∀ x∈B.Ω,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∈B.Ω,actualMPWrittenLaplacian V x=0) :
    (∑ i : Option I,∫ x,actualMPCurrentTest (actualMPWrittenGreenCurrent G V) (B.χ i) x)=0 := by
  classical
  have O : IsOpen B.Ω := (finite_range B.center).isClosed.isOpen_compl
  exact actual_MP_Green_assembled_cutoff_balance Finset.univ B.χ B.Ω O G V
    (fun i _=>(B.smooth i).of_le (by simp)) B.exact_cutoff_support.1 B.exact_cutoff_support.2
    G2 V2 ΔG ΔV
    (fun x i _ j _ neq hj=>B.otherFactorOne neq x (by by_contra h; exact hj (B.zeroJetOutside i x h)))
    B.shell (fun i _=>B.shellCompact i) (fun i _=>B.shellInside i)
    (fun i _ x hx=>B.zeroJetOutside i x hx)

#print axioms otherFactorOne
#print axioms exact_cutoff_support
#print axioms true_weak_Green_flux_balance
end ActualMPSpherePacking
end
end EMClassification.Tod3.Recovery

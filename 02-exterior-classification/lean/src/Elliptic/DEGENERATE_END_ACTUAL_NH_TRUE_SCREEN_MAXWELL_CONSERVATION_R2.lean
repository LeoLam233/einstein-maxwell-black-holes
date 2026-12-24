import TOD4_DEGENERATE_END_ACTUAL_NH_PHYSICAL_WEIGHTED_MAXWELL_ROWS_R2

/-! From genuine d⋆F=0 to the actual screen equation. The
radial factor is differentiated in the original near-horizon
chart before taking r=0. The same positive screen density
weights every raised slot. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenRadialMaxwellCoefficient
    (h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Fin 2) : ℝ :=
  ψ x*actualNHScreenRaisedH h₁ h₂ a b c x i-
    (∑ j : Fin 2,actualNHScreenInverse a b c x i j*chartPartial ψ x (actualNHScreenIx j))-
    ∑ j : Fin 2,∑ k : Fin 2,actualNHScreenRaisedH h₁ h₂ a b c x j*
      actualNHScreenInverse a b c x i k*actualNHScreenMagnetic ζ x j k

theorem actualNH_raw_raise_is_same_Maxwell_tensor
    (g F : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    actualNHTailRaisedMaxwell g F x i j=raiseTwo g F x i j := by
  unfold actualNHTailRaisedMaxwell raiseTwo
  refine Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun l _=>?_))
  ring

theorem actualNH_same_Maxwell_closed_star_gives_densitized_raised_conservation
    (g F : Cov2) (x : SpaceTimeModel) (c : Ix4)
    (hG : MetricJetAt g x) (hsym : (g x).transpose=g x) (hx : (g x).det<0)
    (hneg : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (hD : ∀ i j,DifferentiableAt ℝ (fun y=>raiseTwo g F y i j) x)
    (hs : ∀ᶠ y in 𝓝 x,∀ i j,raiseTwo g F y i j= -raiseTwo g F y j i)
    (law : ∀ i j k,exteriorDerivative (hodgeTwo g F) x i j k=0) :
    (∑ i : Ix4,chartPartial (fun y=>chartVolumeDensity g y*actualNHTailRaisedMaxwell g F y i c) x i)=0 := by
  have J := actual_Maxwell_raised_columns_zero g F x hG hsym hx hneg hD hs law c
  have E := chartVolume_weighted_actual g (raisedColumn g F c) x hG hsym hx (fun i=>hD i c)
  rw [J,mul_zero] at E
  simp_rw [actualNH_raw_raise_is_same_Maxwell_tensor]
  exact E

theorem actualNH_true_screen_Maxwell_conservation_at_sheet
    (ellV h₁ h₂ a b c ψ ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (i : Fin 2) (r : axisRead 1 x=0)
    (p : ∀ᶠ y in 𝓝 x,0<gncScreenDet (a y) (b y) (c y))
    (dR : DifferentiableAt ℝ (fun y=>actualNHScreenDensity a b c y*
      actualNHScreenRadialMaxwellCoefficient h₁ h₂ a b c ψ ζ y i) x)
    (law : let g := actualNHTailMetric ellV h₁ h₂ a b c
      ∑ k : Ix4,chartPartial (fun y=>chartVolumeDensity g y*
        actualNHTailRaisedMaxwell g (actualNHTailMaxwellForm ψ ζ) y k (actualNHScreenIx i)) x k=0) :
    actualNHScreenDensity a b c x*actualNHScreenRadialMaxwellCoefficient h₁ h₂ a b c ψ ζ x i+
      ∑ j : Fin 2,chartPartial (fun y=>actualNHScreenAlternation j i*
        actualNHScreenPhysicalMagnetism a b c ζ y) x (actualNHScreenIx j)=0 := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  let F := actualNHTailMaxwellForm ψ ζ
  let Q := fun (k : Ix4) y=>chartVolumeDensity g y*actualNHTailRaisedMaxwell g F y k (actualNHScreenIx i)
  let Z := fun y=>actualNHScreenDensity a b c y*actualNHScreenRadialMaxwellCoefficient h₁ h₂ a b c ψ ζ y i
  have zero : Q 0=ᶠ[𝓝 x](fun _=>0) := p.mono (fun y Y=>by
    unfold Q g F
    rw [actualNH_true_raised_Maxwell_time_screen_zero ellV h₁ h₂ a b c ψ ζ y Y.ne' i,mul_zero])
  have radial : Q 1=ᶠ[𝓝 x](fun y=>axisRead 1 y*Z y) := p.mono (fun y Y=>by
    unfold Q g F Z actualNHScreenRadialMaxwellCoefficient
    rw [actualNH_four_volume_reads_actual_screen_density ellV h₁ h₂ a b c y Y.le,
      actualNH_same_real_Maxwell_raised_radial_slot ellV h₁ h₂ a b c ψ ζ y Y.ne' i]
    ring)
  have angular (j : Fin 2) : Q (actualNHScreenIx j)=ᶠ[𝓝 x]
      (fun y=>actualNHScreenAlternation j i*actualNHScreenPhysicalMagnetism a b c ζ y) :=
    p.mono (fun y Y=>actualNH_same_true_weighted_Maxwell_screen_rows ellV h₁ h₂ a b c ψ ζ y Y j i)
  have hh (f h : SpaceTimeModel→ℝ) (E : f=ᶠ[𝓝 x]h) (a : Ix4) :
      chartPartial f x a=chartPartial h x a :=
    congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis a)) E.fderiv_eq
  have z : chartPartial (Q 0) x 0=0 := by
    rw [hh _ _ zero]
    unfold chartPartial
    rw [(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply]
  have t : chartPartial (Q 1) x 1=Z x := by
    rw [hh _ _ radial,actualNH_same_written_radial_factor_partial _ _ _ dR,r]
    simp [Z]
  change (∑ k : Ix4,chartPartial (Q k) x k)=0 at law
  rw [Fin.sum_univ_four] at law
  change chartPartial (Q 0) x 0+chartPartial (Q 1) x 1+
      chartPartial (Q (actualNHScreenIx 0)) x (actualNHScreenIx 0)+
      chartPartial (Q (actualNHScreenIx 1)) x (actualNHScreenIx 1)=0 at law
  rw [z,t,hh _ _ (angular 0),hh _ _ (angular 1),zero_add] at law
  rw [Fin.sum_univ_two]
  change _+(_+_)=0
  rw [←add_assoc]
  exact law

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_raw_raise_is_same_Maxwell_tensor
#print axioms EMClassification.Tod4.actualNH_same_Maxwell_closed_star_gives_densitized_raised_conservation
#print axioms EMClassification.Tod4.actualNH_true_screen_Maxwell_conservation_at_sheet

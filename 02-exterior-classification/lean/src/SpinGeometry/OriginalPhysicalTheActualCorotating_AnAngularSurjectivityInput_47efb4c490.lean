import C30RSeatSpin.OriginalPhysicalTheSameTrueFiniteMeridianAndItsNormalizedRoofHaveIdenticalRawFourCoordinates

/-! A compact calculation at the true fixed-radius sphere. The
measurement is made at the rotating material angle, whereas the
frontier of the original cofinal cut is labeled at stationary time
zero. Taking the material angle at the actual height, and using the
same graph's time-fiber law, identifies the precise sphere point.
This avoids inserting a second angular surjectivity hypothesis. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {Q B Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]

theorem c30rTod2_the_same_actual_roof_measures_every_original_marked_angle_by_its_own_physical_corotation_and_recovers_the_original_cut_point
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (k : OpenPartialHomeomorph Y (ℝ×ℝ))
    (act : StationaryFlow Y) (P : Q→B) (u : B→ℝ) (h : SpaceModel→ℝ)
    (σ ε d : ℝ) (σz : σ≠0) (ep : 0<ε) (y : ℝ×ℝ) (w : Y) :
    let p := e.symm (d,w)
    let t := u (P p)/σ
    let wy := act.eval t w
    let x := c30rTod6TrueNormalizedPositiveMeridianLinear ε ((Real.exp (-d),k wy)-(0,y))
    let q := fun (z : SpaceModel) (s : ℝ)=>
      e.symm (-Real.log (ε*z 0),act.eval (-s) (k.symm (y + ε • (z 1,z 2))))
    wy∈k.source →
    (∀ j : ℝ,σ*j=u (P (q x j)) ↔ j=h x) →
    ε*x 0=Real.exp (-d) ∧
    (y.1+ε*x 1,y.2+ε*x 2)=k wy ∧
    h x=t ∧ q x (h x)=p := by
  intro p t wy x q W fiber
  have reading := c30rTod2_the_original_affine_meridian_radius_and_both_angles_are_exactly_recovered_from_its_own_normalized_positions
    ε ep y (Real.exp (-d),k wy)
  have rad : ε*x 0=Real.exp (-d) := congrArg Prod.fst reading
  have ang : (y.1+ε*x 1,y.2+ε*x 2)=k wy := congrArg Prod.snd reading
  have inside : k.symm (y+ε • (x 1,x 2))=wy := by
    change k.symm (y.1+ε*x 1,y.2+ε*x 2)=wy
    rw [ang,k.left_inv W]
  have turn : act.eval (-t) wy=w := by
    change act.eval (-t) (act.eval t w)=w
    rw [←act.add,neg_add_cancel,act.zero]
  have atTime : q x t=p := by
    change e.symm (-Real.log (ε*x 0),act.eval (-t) (k.symm (y+ε • (x 1,x 2))))=e.symm (d,w)
    rw [rad,Real.log_exp,neg_neg,inside,turn]
  have ht : t=h x := (fiber t).mp (by
    rw [atTime]
    dsimp only [t]
    field_simp)
  exact ⟨rad,ang,ht.symm,ht ▸ atTime⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_roof_measures_every_original_marked_angle_by_its_own_physical_corotation_and_recovers_the_original_cut_point

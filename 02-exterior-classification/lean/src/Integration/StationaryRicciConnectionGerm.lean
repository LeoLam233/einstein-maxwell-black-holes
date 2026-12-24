import integration_tod3.StationaryConnectionFamily

/-! Coordinate Ricci variation with the actual θ derivative of
Christoffel substituted as a space-dependent field. The outer
chart derivatives differentiate that same J through true square
mixed derivatives, rather than imposing a new jet relation. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_covariant_Ricci_from_connection_germ
    (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel) (b c : I)
    (jointΓ : ∀ a i j,ContDiffAt ℝ 2
      (fun p : ℝ×SpaceTimeModel=>christoffel (g p.1) p.2 a i j) (θ,x))
    (hSym : ∀ a i j,christoffel (g θ) x a i j=christoffel (g θ) x a j i)
    (hVarSym : ∀ a i j,covariantProductionConnectionAngle g θ x a i j=
      covariantProductionConnectionAngle g θ x a j i)
    (germ : ∀ᶠ y in 𝓝 x,∀ a i j,HasDerivAt (fun t=>christoffel (g t) y a i j)
      (covariantProductionConnectionAngle g θ y a i j) θ) :
    HasDerivAt (fun t=>ricci (g t) x b c)
      (∑ i,(covDConnection (fun a p q=>christoffel (g θ) x a p q)
        (covariantProductionConnectionAngle g θ x)
        (fun d a p q=>chartPartial (fun y=>covariantProductionConnectionAngle g θ y a p q) x d)
        i i b c-
      covDConnection (fun a p q=>christoffel (g θ) x a p q)
        (covariantProductionConnectionAngle g θ x)
        (fun d a p q=>chartPartial (fun y=>covariantProductionConnectionAngle g θ y a p q) x d)
        c i b i)) θ := by
  apply actual_angle_derivative_ricci_covariant g x θ _ _ b c hSym hVarSym germ.self_of_nhds
  intro d a i j
  have h := actual_mixed_chart_angle_derivative
    (fun p : ℝ×SpaceTimeModel=>christoffel (g p.1) p.2 a i j) θ x d (jointΓ a i j)
  have Eq : angleTimeSlot (fun p : ℝ×SpaceTimeModel=>christoffel (g p.1) p.2 a i j) θ
      =ᶠ[𝓝 x] fun y=>covariantProductionConnectionAngle g θ y a i j :=
    germ.mono (fun _ hk=>(hk a i j).deriv)
  unfold chartPartial at h ⊢
  rw [Eq.fderiv_eq] at h
  exact h

theorem actual_covariant_ConnectionAngleSymm (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel)
    (germΓ : ∀ᶠ t in 𝓝 θ,∀ a b c,christoffel (g t) x a b c=christoffel (g t) x a c b)
    (hVar : ∀ a b c,HasDerivAt (fun t=>christoffel (g t) x a b c)
      (covariantProductionConnectionAngle g θ x a b c) θ) (a b c : I) :
    covariantProductionConnectionAngle g θ x a b c=covariantProductionConnectionAngle g θ x a c b := by
  have Eq : (fun t=>christoffel (g t) x a b c)=ᶠ[𝓝 θ] (fun t=>christoffel (g t) x a c b) :=
    germΓ.mono (fun _ hk=>hk a b c)
  rw [←(hVar a b c).deriv,Eq.deriv_eq,(hVar a c b).deriv]

#print axioms actual_covariant_Ricci_from_connection_germ
#print axioms actual_covariant_ConnectionAngleSymm
end
end EMClassification.Tod3.StationaryRicci


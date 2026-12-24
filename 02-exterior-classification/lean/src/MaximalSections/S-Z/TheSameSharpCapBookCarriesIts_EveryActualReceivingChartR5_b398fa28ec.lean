import C30RTod5TheActualCanonicalAngularCapFieldsInTheSameHeterogeneousBookR6
import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6

namespace EMClassification.Tod4
open Set Function Filter Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- Both attached angular velocities are the push of the same true
original angular motion at each actual receiving chart. The Ernst
deformation changes its screen, not its angular action. In the
unchanged outer component its screen is literally the original one
and both zero angular velocities stay zero on every written angle. -/
theorem c30rTod5_the_same_installed_canonical_cap_fields_pay_both_actual_angular_columns_and_the_literal_unchanged_outer_screen
    {I:Type*}
    {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    {V:I→Type*}[∀i,NormedAddCommGroup (V i)][∀i,NormedSpace ℝ (V i)]
    [∀i,ChartedSpace (V i) (Y i)]
    (γf:(Sigma Y)→(ℝ×Ω)→(Ω→L[ℝ]Ω→L[ℝ]ℝ))
    (Yf Wf:(Sigma Y)→(ℝ×Ω)→Ω)
    (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y)
    (inside:I→Bool)(tr:∀i,Y i→ℝ×ℝ×ℝ)
    (θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)
    (F:∀i,StationaryFlow (Y i))(a b:I→ℝ):
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G inside tr
    (∀j z,γf j z=G'.capScreen θ j z ∧
      Yf j z=G'.capY θ j z ∧ Wf j z=G'.capW θ j z)→
    (∀i y,let v : V i:=mfderiv RModel 𝓘(ℝ,V i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
       G.Yfield i 1 y=a i • v ∧ G.Wfield i 1 y=b i • v)→
    (∀i j s y,y∈(θ i j).source→
      let D : V i→L[ℝ]Ω:=mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) y
      let v : V i:=mfderiv RModel 𝓘(ℝ,V i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
      Yf ⟨i,j⟩ (s,θ i j y)=a i • D v ∧ Wf ⟨i,j⟩ (s,θ i j y)=b i • D v) ∧
    ∀i,inside i=false→(∀ y,G.Yfield i 1 y=0 ∧ G.Wfield i 1 y=0)→
      ∀ j s z,γf ⟨i,j⟩ (s,z)=G.capScreen θ ⟨i,j⟩ (1,z) ∧
      Yf ⟨i,j⟩ (s,z)=0 ∧ Wf ⟨i,j⟩ (s,z)=0 := by
  intro G' fields phase
  constructor
  · intro i j s y hy D v
    have e: (θ i j).symm (θ i j y)=y := (θ i j).left_inv hy
    obtain ⟨_,Y,W⟩:=fields ⟨i,j⟩ (s,θ i j y)
    rw [Y,W]
    change (mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) ((θ i j).symm (θ i j y))
      (G.Yfield i 1 ((θ i j).symm (θ i j y))):Ω) = a i • D v ∧
      (mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) ((θ i j).symm (θ i j y))
      (G.Wfield i 1 ((θ i j).symm (θ i j y))):Ω) = b i • D v
    rw [e]
    change D (G.Yfield i 1 y)=_ ∧ D (G.Wfield i 1 y)=_
    obtain ⟨u,w⟩:=phase i y
    rw [u,w]
    exact ⟨D.map_smul (a i) v,D.map_smul (b i) v⟩
  · intro i h rot j s z
    let y:=(θ i j).symm z
    obtain ⟨γ,Y,W⟩:=fields ⟨i,j⟩ (s,z)
    rw [γ,Y,W]
    have q:G'.γ i s y=G.γ i 1 y:=by simp [G',c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,h]
    obtain ⟨Y₀,W₀⟩:=rot y
    refine ⟨?_,?_⟩
    · unfold C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.capScreen
      rw [show G'.γ i s ((θ i j).symm z)=G.γ i 1 ((θ i j).symm z) from q]
    · change (mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) y (G.Yfield i 1 y):Ω)=0 ∧
        (mfderiv 𝓘(ℝ,V i) 𝓘(ℝ,Ω) (θ i j) y (G.Wfield i 1 y):Ω)=0
      simp only [Y₀,W₀,map_zero, and_self]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_installed_canonical_cap_fields_pay_both_actual_angular_columns_and_the_literal_unchanged_outer_screen

import integration_tod3.SpinActualCubeRellich

/-! C30R L4987–4999: each physical cube and each real spin component
use the same approximating spinor index. No chart-by-chart or
componentwise choice of an incompatible limit is allowed. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9700000

theorem actual_one_subsequence_for_finite_dependent_observables
    {I : Type*} [Fintype I] {V : I→Type*} [∀ i,TopologicalSpace (V i)]
    (u : ∀ i,ℕ→V i)
    (compact : ∀ i (f : ℕ→ℕ),StrictMono f→
      ∃ x : V i,∃ t : ℕ→ℕ,StrictMono t ∧ Tendsto (u i ∘ f ∘ t) atTop (𝓝 x)) :
    ∃ f : ℕ→ℕ,StrictMono f ∧
      ∃ x : ∀ i,V i,∀ i,Tendsto (u i ∘ f) atTop (𝓝 (x i)) := by
  classical
  have h (S : Finset I) : ∃ f : ℕ→ℕ,StrictMono f ∧
      ∀ i∈S,∃ x : V i,Tendsto (u i ∘ f) atTop (𝓝 x) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id,strictMono_id,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨f,fm,W⟩ := ih
      obtain ⟨x,g,gm,L⟩ := compact a f fm
      refine ⟨f ∘ g,fm.comp gm,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨x,L⟩
      · obtain ⟨q,T⟩ := W i hi
        exact ⟨q,T.comp gm.tendsto_atTop⟩
  obtain ⟨f,fm,H⟩ := h Finset.univ
  exact ⟨f,fm,fun i=>Classical.choose (H i (Finset.mem_univ _)),
    fun i=>Classical.choose_spec (H i (Finset.mem_univ _))⟩

/-- The scalar component of one given sequence in one actual chart cube. -/
structure ActualWrittenCubeSequence (a c e L : ℝ) where
  Lpositive : 0<L
  M : ℝ
  G : ℝ
  Gnonnegative : 0≤G
  f : ℕ→ℝ→ℝ→ℝ→ℝ
  fx : ℕ→ℝ→ℝ→ℝ→ℝ
  fy : ℕ→ℝ→ℝ→ℝ→ℝ
  fz : ℕ→ℝ→ℝ→ℝ→ℝ
  cf : ∀ j,Continuous (fun y : CubePoint=>f j y.1.1 y.1.2 y.2)
  cx : ∀ j,Continuous (fun y : CubePoint=>fx j y.1.1 y.1.2 y.2)
  cy : ∀ j,Continuous (fun y : CubePoint=>fy j y.1.1 y.1.2 y.2)
  cz : ∀ j,Continuous (fun y : CubePoint=>fz j y.1.1 y.1.2 y.2)
  dx : ∀ j x y z,HasDerivAt (fun t=>f j t y z) (fx j x y z) x
  dy : ∀ j x y z,HasDerivAt (fun t=>f j x t z) (fy j x y z) y
  dz : ∀ j x y z,HasDerivAt (fun t=>f j x y t) (fz j x y z) z
  u : ℕ→RealL2 (cubeLebesgue.restrict (cubeCell a c e L))
  repr : ∀ j,(fun y=>u j y)=ᵐ[cubeLebesgue.restrict (cubeCell a c e L)]
    (fun y=>f j y.1.1 y.1.2 y.2)
  bound : ∀ j,‖u j‖≤M
  gradient : ∀ j,
    (∫ y in cubeCell a c e L,(fx j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
    (∫ y in cubeCell a c e L,(fy j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
    (∫ y in cubeCell a c e L,(fz j y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)≤G

theorem actual_one_subsequence_all_real_components_on_finite_cube_cover
    {I J : Type*} [Fintype I] [Fintype J]
    (a c e L : I→ℝ)
    (u : ∀ i,J→ActualWrittenCubeSequence (a i) (c i) (e i) (L i)) :
    ∃ s : ℕ→ℕ,StrictMono s ∧
      ∃ q : ∀ i, J→RealL2 (cubeLebesgue.restrict (cubeCell (a i) (c i) (e i) (L i))),
        ∀ i j,Tendsto ((u i j).u ∘ s) atTop (𝓝 (q i j)) := by
  have H := actual_one_subsequence_for_finite_dependent_observables
    (I:=I×J)
    (V:=fun ij=>RealL2 (cubeLebesgue.restrict (cubeCell (a ij.1) (c ij.1) (e ij.1) (L ij.1))))
    (fun ij=>(u ij.1 ij.2).u) (by
      intro ij f _
      let v := u ij.1 ij.2
      obtain ⟨z,t,tm,T⟩ := actual_full_cube_strong_scalar_subsequence
        (a ij.1) (c ij.1) (e ij.1) (L ij.1) v.Lpositive v.M v.G v.Gnonnegative
        (v.f ∘ f) (v.fx ∘ f) (v.fy ∘ f) (v.fz ∘ f)
        (fun j=>v.cf (f j)) (fun j=>v.cx (f j)) (fun j=>v.cy (f j)) (fun j=>v.cz (f j))
        (fun j=>v.dx (f j)) (fun j=>v.dy (f j)) (fun j=>v.dz (f j))
        (v.u ∘ f) (fun j=>v.repr (f j)) (fun j=>v.bound (f j)) (fun j=>v.gradient (f j))
      exact ⟨z,t,tm,T⟩)
  obtain ⟨s,sm,q,Q⟩ := H
  exact ⟨s,sm,fun i j=>q (i,j),fun i j=>Q (i,j)⟩

#print axioms actual_one_subsequence_for_finite_dependent_observables
#print axioms actual_one_subsequence_all_real_components_on_finite_cube_cover
end
end EMClassification.Tod3.SpinCompactness

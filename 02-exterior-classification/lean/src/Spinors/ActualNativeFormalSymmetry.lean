import integration_tod3.SpinActualNativeGreenSmooth
import integration_tod3.SpinActualNativeGreenIntegral

/-! Actual compact spin chart tests are closed under the actual
native Dirac. With the original physical volume, the real
Hermitian Dirac pairing is formally symmetric on these tests. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualNativeSpinTest (Ω : Set SpaceModel) (w : SpaceModel→Spin) : Prop :=
  ∀ a,ContDiff ℝ ∞ (fun y=>w y a) ∧ HasCompactSupport (fun y=>w y a) ∧
    tsupport (fun y=>w y a)⊆Ω

theorem actual_native_smooth_from_compact_support_inside
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set SpaceModel} (O : IsOpen Ω) {p : SpaceModel→E}
    (h : ContDiffOn ℝ ∞ p Ω) {K : Set SpaceModel} (Kc : IsCompact K) (KΩ : K⊆Ω)
    (zero : ∀ y,y∉K→p y=0) : ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p⊆Ω := by
  have S : tsupport p⊆K := closure_minimal (fun y hy=>by
    by_contra k
    exact hy (zero y k)) Kc.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x=>?_ ),Kc.of_isClosed_subset (isClosed_tsupport p) S,S.trans KΩ⟩
  by_cases hx : x∈Ω
  · exact h.contDiffAt (O.mem_nhds hx)
  · have z : ∀ᶠ y in 𝓝 x,y∉K := Kc.isClosed.isOpen_compl.mem_nhds (fun y=>hx (KΩ y))
    exact (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq (z.mono zero)

theorem actual_native_Dirac_preserves_compact_test
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (w : SpaceModel→Spin) (hw : ActualNativeSpinTest Ω w) :
    ActualNativeSpinTest Ω (actualNativeCovariantDirac h w) := by
  let K := tsupport (fun y=>w y 0)∪tsupport (fun y=>w y 1)
  have Kc : IsCompact K := (hw 0).2.1.union (hw 1).2.1
  have KΩ : K⊆Ω := union_subset (hw 0).2.2 (hw 1).2.2
  have no (y : SpaceModel) (hy : y∉K) (a : Fin 2) : y∉tsupport (fun t=>w t a) := by
    fin_cases a
    · exact fun ha=>hy (Or.inl ha)
    · exact fun ha=>hy (Or.inr ha)
  intro r
  refine actual_native_smooth_from_compact_support_inside (p:=fun y=>actualNativeCovariantDirac h w y r) O
    (actual_native_Dirac_components_smooth Ω O h H sym pos w (fun a=>(hw a).1.contDiffOn) r) Kc KΩ ?_
  intro y hy
  have z : w y=0 := funext (fun a=>image_eq_zero_of_notMem_tsupport
    (f:=fun t : SpaceModel=>w t a) (x:=y) (no y hy a))
  have P (i : Ix3) : actualNativeSpinPartial i w y=0 := by
    funext a
    rw [actualNativeSpinPartial,fderiv_of_notMem_tsupport ℝ (no y hy a)]
    rfl
  simp [actualNativeCovariantDirac,actualCovariantDiracJet,z,P,writtenSpinConnection,clV,cl]
  fin_cases r <;> rfl

theorem actual_native_compact_weighted_pair_integrable
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z w : SpaceModel→Spin) (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (hw : ActualNativeSpinTest Ω w) :
    Integrable (fun y=>actualHorizontalChartDensity h y * hRe (z y) (w y)) := by
  let K := tsupport (fun y=>w y 0)∪tsupport (fun y=>w y 1)
  have Kc : IsCompact K := (hw 0).2.1.union (hw 1).2.1
  have KΩ : K⊆Ω := union_subset (hw 0).2.2 (hw 1).2.2
  have δ (y : SpaceModel) (hy : y∈Ω) : 0<(h y).det := by
    obtain ⟨G,T⟩ := actual_spin_coframe_gram_positive (h y) (sym y hy) (pos y hy)
    rw [←G,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos T T
  have d : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) Ω :=
    (actualMatrix_det_contDiffOn Ω h H).sqrt (fun y hy=>(δ y hy).ne')
  have h₁ := d.mul (actual_native_hRe_components_smooth Ω z w hz (fun a=>(hw a).1.contDiffOn))
  have eq (y : SpaceModel) (hy : y∉K) : actualHorizontalChartDensity h y*hRe (z y) (w y)=0 := by
    have W (a : Fin 2) : w y a=0 := by
      fin_cases a
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 0) (x:=y)
          (fun m=>hy (Or.inl m))
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 1) (x:=y)
          (fun m=>hy (Or.inr m))
    simp [show w y=0 from funext W,hRe]
  obtain ⟨s,k,_⟩ := actual_native_smooth_from_compact_support_inside O h₁ Kc KΩ eq
  exact s.continuous.integrable_of_hasCompactSupport k

theorem actual_native_Dirac_formal_symmetry
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z w : SpaceModel→Spin) (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (hw : ActualNativeSpinTest Ω w) :
    (∫ y,actualHorizontalChartDensity h y*hRe (actualNativeCovariantDirac h z y) (w y))=
      ∫ y,actualHorizontalChartDensity h y*hRe (z y) (actualNativeCovariantDirac h w y) := by
  have cw := fun a=>(hw a).2
  have ws := fun a=>(hw a).1.contDiffOn (s:=Ω)
  have hb (i : Ix3) := actual_native_spin_current_smooth_compact Ω O h H sym pos z w hz ws cw i
  have eq := actual_native_spin_green_integral_of_current Ω O h H sym pos z w
    (fun x hx a=>((hz a).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    (fun x _ a=>(hw a).1.differentiable (by simp) x)
    (fun a=>(cw a).2) (fun i=>(hb i).1.of_le (by simp)) (fun i=>(hb i).2)
  have zl := actual_native_compact_weighted_pair_integrable Ω O h H sym pos
    (actualNativeCovariantDirac h z) w
    (actual_native_Dirac_components_smooth Ω O h H sym pos z hz) hw
  have wr := actual_native_compact_weighted_pair_integrable Ω O h H sym pos z
    (actualNativeCovariantDirac h w) hz (actual_native_Dirac_preserves_compact_test Ω O h H sym pos w hw)
  simp_rw [mul_sub] at eq
  rw [integral_sub zl wr] at eq
  exact sub_eq_zero.mp eq

#print axioms actual_native_Dirac_preserves_compact_test
#print axioms actual_native_Dirac_formal_symmetry
end
end EMClassification.Tod3.SpinClifford

import integration_tod3.SpinActualNativeNormalizedH1Slots

/-! Smooth coefficients of the *same* true plus-connection give
one compact bound independent of the growing regularizer and of
the spinor test. This is what turns its physical energy into a
uniform written H¹ bound in the actual cube coordinate. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

def actualNativePlusRealRow (h : SpatialCov2) (E : SpaceModel→Tangent)
    (i : Ix3) (a b : SpinRealSlot) (x : SpaceModel) : ℝ :=
  readSpinRealSlot (actualNativePlusCoordinateLower h x (E x) i (spinRealSlotTest b)) a

theorem actual_native_Clifford_smooth_two_local_fields
    (O : Set SpaceModel) (V : SpaceModel→Tangent) (z : SpaceModel→Spin)
    (V₀ : ∀ j,ContDiffOn ℝ ∞ (fun y=>V y j) O)
    (z₀ : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) O) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>clV (V y) (z y) a) O := by
  have G (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>cl j (z y) a) O := by
    fin_cases j <;> fin_cases a
    · exact contDiffOn_const.mul (z₀ 1)
    · exact contDiffOn_const.mul (z₀ 0)
    · exact z₀ 1
    · exact (z₀ 0).neg
    · exact contDiffOn_const.mul (z₀ 0)
    · exact contDiffOn_const.mul (z₀ 1)
  have S : (fun y=>clV (V y) (z y) a)=fun y=>∑ j : Ix3,V y j • cl j (z y) a := by
    funext y
    rw [actual_native_Clifford_basis_real_sum,Finset.sum_apply]
    rfl
  rw [S,show (fun y=>∑ j : Ix3,V y j • cl j (z y) a)=
    (fun y=>V y 0 • cl 0 (z y) a+V y 1 • cl 1 (z y) a+V y 2 • cl 2 (z y) a) by
      funext y; simp only [Fin.sum_univ_three,add_assoc]]
  exact (((V₀ 0).smul (G 0)).add ((V₀ 1).smul (G 1))).add ((V₀ 2).smul (G 2))

theorem actual_native_plus_real_connection_rows_smooth
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy : ∀ y∈O,∀ i j,h y i j=h y j i)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (S : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) O)
    (i : Ix3) (a b : SpinRealSlot) :
    ContDiffOn ℝ ∞ (actualNativePlusRealRow h E i a b) O := by
  let q := spinRealSlotTest b
  let V := fun (x : SpaceModel) j=>actualSpinCoframe (h x) j i
  obtain ⟨C,_⟩ := actual_native_spin_frames_smooth O h H sy po
  have clV₀ (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>clV (V y) q j) O :=
    actual_native_Clifford_smooth_two_local_fields O V (fun _=>q) (fun k=>C k i)
      (fun _=>contDiffOn_const) j
  have clE (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>clV (E y) (clV (V y) q) j) O :=
    actual_native_Clifford_smooth_two_local_fields O E (fun y=>clV (V y) q) S clV₀ j
  have G (j : Fin 3) : ContDiffOn ℝ ∞ (fun y=>((actualNativeSpinFrameGamma h y i j/2:ℝ):ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((actual_native_spin_coefficient_smooth O Oo h H sy po i j).div_const 2)
  have Γ (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>writtenSpinConnection (actualNativeSpinFrameGamma h y i) q j) O := by
    change ContDiffOn ℝ ∞ (fun y=>
      ((actualNativeSpinFrameGamma h y i 0/2:ℝ):ℂ)*(cl 0 (cl 1 q) j)+
      ((actualNativeSpinFrameGamma h y i 1/2:ℝ):ℂ)*(cl 0 (cl 2 q) j)+
      ((actualNativeSpinFrameGamma h y i 2/2:ℝ):ℂ)*(cl 1 (cl 2 q) j)) O
    exact (((G 0).mul contDiffOn_const).add ((G 1).mul contDiffOn_const)).add ((G 2).mul contDiffOn_const)
  have c (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>actualNativePlusCoordinateLower h y (E y) i q j) O := by
    change ContDiffOn ℝ ∞ (fun y=>
      -(writtenSpinConnection (actualNativeSpinFrameGamma h y i) q j)-
        (1/2:ℝ) • clV (E y) (clV (V y) q) j) O
    have c : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(1/2:ℝ)) O := contDiffOn_const
    exact (Γ j).neg.sub (c.smul (clE j))
  rcases a with ⟨j,im⟩
  cases im
  · exact Complex.reCLM.contDiff.comp_contDiffOn (c j)
  · exact Complex.imCLM.contDiff.comp_contDiffOn (c j)

theorem actual_finite_local_chart_families_uniformly_bounded_on_compact
    {I : Type*} [Fintype I] (f : I→SpaceModel→ℝ)
    {K : Set SpaceModel} (Kc : IsCompact K) (C : ∀ i,ContinuousOn (f i) K) :
    ∃ B : ℝ,0≤B ∧ ∀ i x,x∈K→|f i x|≤B := by
  classical
  have H (i : I) : ∃ b : ℝ,0≤b ∧ ∀ x∈K,|f i x|≤b := by
    by_cases h : K.Nonempty
    · obtain ⟨x,hx,H⟩ := Kc.exists_isMaxOn (f:=fun x=>|f i x|) h (C i).abs
      exact ⟨|f i x|,abs_nonneg _,fun y hy=>H hy⟩
    · exact ⟨0,le_rfl,fun x hx=>(h ⟨x,hx⟩).elim⟩
  choose b hB hb using H
  refine ⟨∑ i,b i,Finset.sum_nonneg (fun i _=>hB i),?_⟩
  intro i x hx
  exact (hb i x hx).trans (Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i))

theorem actual_native_same_compact_connection_coefficients_get_one_uniform_price
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy : ∀ y∈O,∀ i j,h y i j=h y j i)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (S : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) O)
    {K : Set SpaceModel} (Kc : IsCompact K) (sub : K⊆O) :
    ∃ B : ℝ,0≤B ∧
      (∀ x∈K,∀ k i,|actualSpinCoframe (h x) k i|≤B) ∧
      ∀ x∈K,∀ (i : Ix3) (a b : SpinRealSlot),|actualNativePlusRealRow h E i a b x|≤B := by
  obtain ⟨C,_⟩ := actual_native_spin_frames_smooth O h H sy po
  obtain ⟨B, B₀, Bp⟩ := actual_finite_local_chart_families_uniformly_bounded_on_compact
    (fun ab : Ix3×Ix3=>fun y=>actualSpinCoframe (h y) ab.1 ab.2) Kc
    (fun ab=>(C ab.1 ab.2).continuousOn.mono sub)
  obtain ⟨D, _, Dp⟩ := actual_finite_local_chart_families_uniformly_bounded_on_compact
    (fun ab : Ix3×SpinRealSlot×SpinRealSlot=>actualNativePlusRealRow h E ab.1 ab.2.1 ab.2.2) Kc
    (fun ab=>(actual_native_plus_real_connection_rows_smooth O Oo h E H sy po S _ _ _).continuousOn.mono sub)
  exact ⟨max B D,B₀.trans (le_max_left _ _),
    fun x hx k i=>(Bp (k,i) x hx).trans (le_max_left _ _),
    fun x hx i a b=>(Dp (i,a,b) x hx).trans (le_max_right _ _)⟩

#print axioms actual_native_plus_real_connection_rows_smooth
#print axioms actual_native_same_compact_connection_coefficients_get_one_uniform_price
end
end EMClassification.Tod3.SpinClifford

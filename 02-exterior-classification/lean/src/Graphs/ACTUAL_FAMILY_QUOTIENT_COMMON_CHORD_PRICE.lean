import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_CHORD_LOADS_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The quantitative chord-average estimate uses a prescribed common
derivative bound; separate compactness constants for separate annuli
are not needed. -/
theorem actualGraph_true_chord_uniform_average_prescribed_bound
    (F : ActualGraphFullJet→ℝ) (K : Set ActualGraphFullJet) (M : ℝ)
    (hD : ContinuousOn (fderiv ℝ F) K) (bound : ∀ a∈K,‖fderiv ℝ F a‖≤M)
    (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ) (d : ActualGraphFullJet)
    (seg : ∀ t∈Icc (0:ℝ) 1, actualGraphOriginalChord u e h x t∈K) :
    |actualGraphChordAverage F u e h d x|≤M*‖d‖ := by
  have hC := hD.comp (actualGraph_actual_chord_continuous u x e h).continuousOn seg
  have C : ContinuousOn (fun t=>fderiv ℝ F (actualGraphOriginalChord u e h x t) d) (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_continuousOn hC
  apply actualGraph_true_chord_average_abs_bound F u e h d x _ (C.intervalIntegrable_of_Icc zero_le_one)
  intro t T
  rw [←Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (bound _ (seg t T)) (norm_nonneg _))

/-- The same universal true quotient prices can be shared by all
physical annuli with common derivative bounds and a common slope cap. -/
theorem actualGraph_true_quotient_prescribed_physical_loads
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (K : Set ActualGraphFullJet) (M : ℝ) (M0 : 0≤M)
    (fD : ∀ i,ContinuousOn (fderiv ℝ (F i)) K) (gD : ContinuousOn (fderiv ℝ G) K)
    (Fprice : ∀ i a,a∈K→‖fderiv ℝ (F i) a‖≤M)
    (Gprice : ∀ a∈K,‖fderiv ℝ G a‖≤M) (L : NNReal) :
    ∀ (u : SpaceModel→ℝ) (_hu : LipschitzWith L u) (x : SpaceModel) (k : Ix3) (h : ℝ)
      (_hh : h≠0) (_seg : ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis k) h x t∈K),
    let e := endUnitAxis k
    let w := actualGraphDifferenceQuotient u e h
    let a := fun i=>actualGraphChordAverage (F i) u e h
    let g := actualGraphChordAverage G u e h
    (∀ i j,|a i (0,0,endUnitAxis j) x|≤M+(L:ℝ)*M) ∧
    (∀ i,|a i (e,0,0) x+w x*a i (0,1,0) x|≤M+(L:ℝ)*M) ∧
    (∀ i,|g (0,0,endUnitAxis i) x|≤M+(L:ℝ)*M) ∧
    |g (e,0,0) x+w x*g (0,1,0) x|≤M+(L:ℝ)*M := by
  intro u hu x k h hh seg e w a g
  have ML : M≤M+(L:ℝ)*M := le_add_of_nonneg_right (mul_nonneg L.coe_nonneg M0)
  have axis (i : Ix3) : ‖endUnitAxis i‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have qnorm (i : Ix3) : ‖((0,0,endUnitAxis i):ActualGraphFullJet)‖=1 := by
    norm_num [Prod.norm_def,axis]
  have enorm : ‖((e,0,0):ActualGraphFullJet)‖=1 := by
    simp only [e,Prod.norm_def,norm_zero,axis,max_self,zero_le_one,max_eq_left]
  have onorm : ‖((0,1,0):ActualGraphFullJet)‖=1 := by
    simp [Prod.norm_def]
  have wP : |w x|≤(L:ℝ) := by
    simpa only [w,e,axis,mul_one] using actualGraph_difference_quotient_lipschitz_bound u L hu x e h hh
  have Fp (i : Ix3) (d : ActualGraphFullJet) (hd : ‖d‖=1) : |a i d x|≤M :=
    (actualGraph_true_chord_uniform_average_prescribed_bound (F i) K M (fD i) (Fprice i)
      u x e h d seg).trans_eq (by rw [hd,mul_one])
  have Gp (d : ActualGraphFullJet) (hd : ‖d‖=1) : |g d x|≤M :=
    (actualGraph_true_chord_uniform_average_prescribed_bound G K M gD Gprice
      u x e h d seg).trans_eq (by rw [hd,mul_one])
  exact ⟨fun i j=>(Fp i _ (qnorm j)).trans ML,
    fun i=>actualGraph_chord_zeroth_load_price L M M wP (Fp i _ onorm) (Fp i _ enorm),
    fun i=>(Gp _ (qnorm i)).trans ML,
    actualGraph_chord_zeroth_load_price L M M wP (Gp _ onorm) (Gp _ enorm)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_chord_uniform_average_prescribed_bound
#print axioms EMClassification.Tod4.actualGraph_true_quotient_prescribed_physical_loads

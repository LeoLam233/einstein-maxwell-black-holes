import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_AVERAGE_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_COERCIVITY_R2
/-! Compact original jet sets control the whole family of
linearized coefficients, independently of the difference step.
No bound is delegated to a replacement auxiliary field. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_difference_quotient_lipschitz_bound
    (u : SpaceModel→ℝ) (C : NNReal) (hu : LipschitzWith C u)
    (x e : SpaceModel) (h : ℝ) (hh : h≠0) :
    |actualGraphDifferenceQuotient u e h x|≤(C:ℝ)*‖e‖ := by
  have H := hu.dist_le_mul (x+h • e) x
  rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at H
  unfold actualGraphDifferenceQuotient
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hh)).2 (H.trans_eq (by ring))

theorem actualGraph_actual_chord_continuous (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ) :
    Continuous (actualGraphOriginalChord u e h x) := by
  unfold actualGraphOriginalChord
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem actualGraph_chord_average_uniform_from_compact
    (F : ActualGraphFullJet→ℝ) (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (hD : ContinuousOn (fderiv ℝ F) K) :
    ∃ M≥0,∀ (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ) (d : ActualGraphFullJet),
      (∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u e h x t∈K) →
      |actualGraphChordAverage F u e h d x|≤M*‖d‖ := by
  obtain ⟨K₀,b₀⟩ := hK.exists_bound_of_continuousOn hD
  let M := max K₀ 0
  refine ⟨M,le_max_right _ _,?_⟩
  intro u x e h d seg
  have hC := hD.comp (actualGraph_actual_chord_continuous u x e h).continuousOn seg
  have C : ContinuousOn (fun t=>fderiv ℝ F (actualGraphOriginalChord u e h x t) d) (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_continuousOn hC
  apply actualGraph_true_chord_average_abs_bound F u e h d x _ (C.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  rw [←Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((b₀ _ (seg t ht)).trans (le_max_left _ _)) (norm_nonneg _))

theorem actualGraph_quotient_uniform_physical_loads
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (fD : ∀ i,ContinuousOn (fderiv ℝ (F i)) K) (gD : ContinuousOn (fderiv ℝ G) K)
    (L : NNReal) :
    ∃ B≥0,∀ (u : SpaceModel→ℝ) (_hu : LipschitzWith L u) (x : SpaceModel) (k : Ix3) (h : ℝ)
      (_hh : h≠0) (_seg : ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis k) h x t∈K),
    let e := endUnitAxis k
    let w := actualGraphDifferenceQuotient u e h
    let a := fun i=>actualGraphChordAverage (F i) u e h
    let g := actualGraphChordAverage G u e h
    (∀ i j,|a i (0,0,endUnitAxis j) x|≤B) ∧
    (∀ i,|a i (e,0,0) x+w x*a i (0,1,0) x|≤B) ∧
    (∀ i,|g (0,0,endUnitAxis i) x|≤B) ∧
    |g (e,0,0) x+w x*g (0,1,0) x|≤B := by
  have hf (i : Ix3) := actualGraph_chord_average_uniform_from_compact (F i) K hK (fD i)
  choose A hA pA using hf
  obtain ⟨D,hD,pD⟩ := actualGraph_chord_average_uniform_from_compact G K hK gD
  let M := (∑ i : Ix3,A i)+D
  have s₀ : 0≤∑ i : Ix3,A i := Finset.sum_nonneg (fun i _=>hA i)
  have m₀ : 0≤M := add_nonneg s₀ hD
  have bound (i : Ix3) : A i≤M :=
    (Finset.single_le_sum (fun j _=>hA j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right hD)
  have boundD : D≤M := le_add_of_nonneg_left s₀
  have ML : M≤M+(L:ℝ)*M := le_add_of_nonneg_right (mul_nonneg L.coe_nonneg m₀)
  refine ⟨M+(L:ℝ)*M,by positivity,?_⟩
  intro u hu x k h hh seg e w a g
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
    ((pA i u x e h d seg).trans_eq (by rw [hd,mul_one])).trans (bound i)
  have Gp (d : ActualGraphFullJet) (hd : ‖d‖=1) : |g d x|≤M :=
    ((pD u x e h d seg).trans_eq (by rw [hd,mul_one])).trans boundD
  exact ⟨fun i j=>(Fp i _ (qnorm j)).trans ML,
    fun i=>actualGraph_chord_zeroth_load_price L M M wP (Fp i _ onorm) (Fp i _ enorm),
    fun i=>(Gp _ (qnorm i)).trans ML,
    actualGraph_chord_zeroth_load_price L M M wP (Gp _ onorm) (Gp _ enorm)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_difference_quotient_lipschitz_bound
#print axioms EMClassification.Tod4.actualGraph_actual_chord_continuous
#print axioms EMClassification.Tod4.actualGraph_chord_average_uniform_from_compact
#print axioms EMClassification.Tod4.actualGraph_quotient_uniform_physical_loads

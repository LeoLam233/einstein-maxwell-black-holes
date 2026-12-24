import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Flatness of every written metric-defect derivative on the
same bifurcate zero section gives arbitrary radial gain.
The mean-value path runs from the same tangential label,
not from a fixed corner point. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFaceNormalProjection_idempotent (x : SpaceTimeModel) :
    actualFaceNormalProjection (actualFaceNormalProjection x)=actualFaceNormalProjection x := by
  apply PiLp.ext
  intro i
  rw [actualFaceNormalProjection_read]
  by_cases h : i=0 ∨ i=1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,actualFaceNormalProjection_read,ite_eq_right h]

theorem actualFaceAmbientAxis_sum (x : SpaceTimeModel) :
    (∑ i : Ix4,x i • actualFaceAmbientAxis i)=x := by
  simpa only [actualFaceAmbientAxis,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun Ix4 ℝ).sum_repr x

set_option maxHeartbeats 1400000 in
theorem actualFace_same_flat_field_all_radial_prices
    (f : SpaceTimeModel→ℝ) (O : Opens SpaceTimeModel) (K : Set SpaceTimeModel)
    (hK : IsCompact K) (cK : Convex ℝ K) (ko : K⊆O)
    (pr : ∀ x∈K,x-actualFaceNormalProjection x∈K)
    (h : ContDiffOn ℝ ∞ f O)
    (flat : ∀ p∈K,actualGraphNormalRadius p=0→∀ I : List Ix4,
      actualFaceAxisWord actualFaceAmbientAxis I f p=0) :
    ∀ n : ℕ,∀ I : List Ix4,∃ C≥0,∀ x∈K,
      |actualFaceAxisWord actualFaceAmbientAxis I f x|≤C*(actualGraphNormalRadius x)^n := by
  intro n
  induction n with
  | zero =>
    intro I
    have wC : ContinuousOn (fun x=>|actualFaceAxisWord actualFaceAmbientAxis I f x|) K :=
      ((actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I O f h).continuousOn.mono ko).abs
    obtain ⟨B,hB⟩ := hK.bddAbove_image wC
    refine ⟨max B 0,le_max_right _ _,fun x hx=>?_⟩
    rw [pow_zero,mul_one]
    exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  | succ n ih =>
    intro I
    choose C Cp Cb using fun i : Ix4=>ih (i::I)
    let T := ∑ i : Ix4,C i
    have T₀ : 0≤T := Finset.sum_nonneg (fun i _=>Cp i)
    refine ⟨T,T₀,?_⟩
    intro x hx
    let y := x-actualFaceNormalProjection x
    let d := actualFaceNormalProjection x
    let r := actualGraphNormalRadius x
    have yK : y∈K := pr x hx
    have yd : y+d=x := by dsimp only [y,d]; abel
    have py : actualFaceNormalProjection y=0 := by
      dsimp [y]
      rw [map_sub,actualFaceNormalProjection_idempotent,sub_self]
    have dy : actualFaceNormalProjection d=d := actualFaceNormalProjection_idempotent x
    have rz : actualGraphNormalRadius y=0 := by rw [←actualFaceNormalProjection_norm,py,norm_zero]
    have r₀ : 0≤r := Real.sqrt_nonneg _
    have rd : ‖d‖=r := actualFaceNormalProjection_norm x
    let γ := fun t : ℝ=>y+t • d
    let F := actualFaceAxisWord actualFaceAmbientAxis I f
    have gK (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ t∈K := by
      have Z := cK yK hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have e : γ t=(1-t) • y+t • x := by
        unfold γ
        rw [←yd]
        module
      rwa [←e] at Z
    have γr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : actualGraphNormalRadius (γ t)=t*r := by
      rw [←actualFaceNormalProjection_norm]
      change ‖actualFaceNormalProjection (y+t • d)‖=_
      rw [map_add,map_smul,py,zero_add,dy,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,rd]
    have hγ (t : ℝ) : HasDerivAt γ d t := by
      unfold γ
      simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const d).const_add y
    have Fd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        HasDerivAt (F∘γ) (fderiv ℝ F (γ t) d) t := by
      have S := (actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I O f h).contDiffAt
        (O.isOpen.mem_nhds (ko (gK t ht)))
      exact (S.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have bd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |fderiv ℝ F (γ t) d|≤T*r^(n+1) := by
      conv_lhs => rw [←actualFaceAmbientAxis_sum d,map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i : Ix4,r*(C i*r^n) := by
          apply Finset.sum_le_sum
          intro i _
          rw [map_smul,smul_eq_mul,abs_mul]
          have hd : |d i|≤r := by
            rw [←rd]
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d i
          have df := Cb i (γ t) (gK t ht)
          rw [γr t ht] at df
          have le : t*r≤r := mul_le_of_le_one_left r₀ ht.2
          have Pr : (t*r)^n≤r^n := pow_le_pow_left₀ (mul_nonneg ht.1 r₀) le n
          exact mul_le_mul hd (df.trans (mul_le_mul_of_nonneg_left Pr (Cp i)))
            (abs_nonneg _) r₀
        _ = _ := by
          rw [pow_succ,show T*(r^n*r)=r*(T*r^n) by ring]
          unfold T
          rw [Finset.sum_mul,Finset.mul_sum]
    have Fm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=F∘γ) (fun t ht=>(Fd t ht).hasDerivWithinAt) (fun t ht=>by
        rw [Real.norm_eq_abs]
        exact bd t ⟨ht.1,ht.2.le⟩)
    have g0 : γ 0=y := by simp [γ]
    have g1 : γ 1=x := by simpa [γ] using yd
    have fy : F y=0 := flat y yK rz I
    simpa only [Function.comp_apply,g0,g1,fy,sub_zero,Real.norm_eq_abs] using Fm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_same_flat_field_all_radial_prices

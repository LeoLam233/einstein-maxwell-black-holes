import TOD4_GRAPH_PHYSICAL_ANGLE_R2

/-! A quantitative form of convexity for the actual graph-normal
cone. A whole conormal chord keeps a definite pressure margin, even
where the stationary generator itself is spacelike. The same metric
duality, normal sign and time-affine constraint are kept throughout. -/
namespace EMClassification.Tod4
open scoped Manifold BigOperators
noncomputable section

theorem graphMinkowski_same_time_pair_negative (u v : SpaceTimeModel)
    (hu : 0<u 0) (hv : 0<v 0)
    (huu : graphMinkowskiPair u u<0) (hvv : graphMinkowskiPair v v<0) :
    graphMinkowskiPair u v<0 := by
  let U := ∑ i : Ix3,(u i.succ)^2
  let V := ∑ i : Ix3,(v i.succ)^2
  let D := ∑ i : Ix3,u i.succ*v i.succ
  have hU₀ : 0≤U := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hV₀ : 0≤V := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hU : U<(u 0)^2 := by
    change -(u 0*u 0)+(∑ i : Ix3,u i.succ*u i.succ)<0 at huu
    rw [show U=(∑ i : Ix3,u i.succ*u i.succ) by simp only [U,pow_two],pow_two]
    linarith only [huu]
  have hV : V<(v 0)^2 := by
    change -(v 0*v 0)+(∑ i : Ix3,v i.succ*v i.succ)<0 at hvv
    rw [show V=(∑ i : Ix3,v i.succ*v i.succ) by simp only [V,pow_two],pow_two]
    linarith only [hvv]
  have hCS : D^2≤U*V := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Ix3=>u i.succ) (fun i : Ix3=>v i.succ)
  have hP : 0<u 0*v 0 := mul_pos hu hv
  have hP₂ : U*V<(u 0*v 0)^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hU.le hV₀).trans_lt
      (mul_lt_mul_of_pos_left hV (sq_pos_of_pos hu))
  by_contra! h
  have hD : u 0*v 0≤D := by
    change 0≤ -(u 0*v 0)+D at h
    linarith only [h]
  have hD₂ : (u 0*v 0)^2≤D^2 := (sq_le_sq₀ hP.le (hP.le.trans hD)).2 hD
  exact (not_lt_of_ge hD₂) (hCS.trans_lt hP₂)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualGraphConormal_pressure_margin
    (g : MetricField M) (hg : LorentzSignature g) (x : M)
    (A : TVec x ≃L[ℝ] SpaceTimeModel)
    (hA : ∀ u v,g x u v=graphMinkowskiPair (A u) (A v))
    (T u v : TVec x) (hu : 0<A u 0) (hv : 0<A v 0)
    (hU : g x u T=1) (hV : g x v T=1)
    (δ t : ℝ) (hδ : 0<δ) (hδu : δ≤ -g x u u) (hδv : δ≤ -g x v v)
    (ht₀ : 0≤t) (ht₁ : t≤1) :
    let w := (1-t) • u+t • v
    g x w T=1 ∧ 0<A w 0 ∧ δ/2≤ -g x w w := by
  let a := 1-t
  let w := a • u+t • v
  have ha : 0≤a := sub_nonneg.mpr ht₁
  have ht : a+t=1 := sub_add_cancel _ _
  have hpU : graphMinkowskiPair (A u) (A u)<0 := by
    rw [←hA]
    linarith only [hδ,hδu]
  have hpV : graphMinkowskiPair (A v) (A v)<0 := by
    rw [←hA]
    linarith only [hδ,hδv]
  have hPair : g x u v<0 := by
    rw [hA]
    exact graphMinkowski_same_time_pair_negative (A u) (A v) hu hv hpU hpV
  have hSym := actualMetric_symmetry g hg x u v
  have hA' : A w 0 = a*(A u 0)+t*(A v 0) := by
    change A (a • u+t • v) 0=_
    rw [map_add,map_smul,map_smul]
    rfl
  change g x w T=1 ∧ 0<A w 0 ∧ δ/2≤ -g x w w
  constructor
  · change g x (a • u+t • v) T=1
    simpa only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hU,hV,mul_one] using ht
  constructor
  · rw [hA']
    by_cases ha' : a=0
    · rw [ha',zero_mul,zero_add]
      exact mul_pos (by linarith only [ht,ha']) hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) hu) (mul_nonneg ht₀ hv.le)
  · have hW : -g x w w = a^2*(-g x u u)+t^2*(-g x v v)-2*a*t*g x u v := by
      change -g x (a • u+t • v) (a • u+t • v)=_
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hSym]
      ring
    have hMin : 1/2≤a^2+t^2 := by
      nlinarith only [sq_nonneg (a-t),congrArg (fun x : ℝ=>x^2) ht]
    have hCross : 0≤ -(2*a*t*g x u v) := neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hPair.le)
    rw [hW]
    have h1 := mul_le_mul_of_nonneg_left hδu (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hδv (sq_nonneg t)
    have h3 := mul_le_mul_of_nonneg_right hMin hδ.le
    linarith only [h1,h2,h3,hCross]

theorem actualGraphConormal_chord_symbol_positive
    (g : MetricField M) (hg : LorentzSignature g) (x : M)
    (A : TVec x ≃L[ℝ] SpaceTimeModel)
    (hA : ∀ u v,g x u v=graphMinkowskiPair (A u) (A v))
    (T u v η : TVec x) (hu : 0<A u 0) (hv : 0<A v 0)
    (hU : g x u T=1) (hV : g x v T=1) (he : g x η T=0) (hη : η≠0)
    (δ t ρ : ℝ) (hδ : 0<δ) (hδu : δ≤ -g x u u) (hδv : δ≤ -g x v v)
    (ht₀ : 0≤t) (ht₁ : t≤1) (hρ : 0<ρ) :
    let w := (1-t) • u+t • v
    let P := -g x w w
    0 < ρ/Real.sqrt P * (g x η η+(g x η w)^2/P) := by
  let w := (1-t) • u+t • v
  obtain ⟨hw,_,hp⟩ := actualGraphConormal_pressure_margin g hg x A hA T u v hu hv hU hV
    δ t hδ hδu hδv ht₀ ht₁
  have hP : 0 < -g x w w := (half_pos hδ).trans_le hp
  exact (trueGraphFluxLine_strictSymbol g hg x ρ T w η hρ hP hw he hη).2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphMinkowski_same_time_pair_negative
#print axioms EMClassification.Tod4.actualGraphConormal_pressure_margin
#print axioms EMClassification.Tod4.actualGraphConormal_chord_symbol_positive
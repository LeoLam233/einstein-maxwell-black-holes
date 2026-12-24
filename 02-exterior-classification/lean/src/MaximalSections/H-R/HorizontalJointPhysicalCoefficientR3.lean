import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BUNDLE_R5
import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric ContinuousLinearMap Asymptotics
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

local instance (K : Set SpaceModel) (α : ℝ) : NormedAddCommGroup (actualGraphHolderSubmodule K α) :=
  (actualGraphHolderSubmodule K α).normedAddCommGroup
local instance (K : Set SpaceModel) (α : ℝ) : NormedSpace ℝ (actualGraphHolderSubmodule K α) :=
  Submodule.normedSpace (actualGraphHolderSubmodule K α)

private theorem actualGraph_compact_smooth_scalar_is_its_same_physical_Holder_atom
    (K : Set SpaceModel) (Kc : IsCompact K) (Kconv : Convex ℝ K)
    (diam : ∀ x∈K,∀ y∈K,‖x-y‖≤1)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) (u : SpaceModel→ℝ)
    (us : ∀ x∈K,ContDiffAt ℝ 1 u x) :
    ∃ v : actualGraphHolderSubmodule K α,∀ x : K,v.val.1 x=u x.val := by
  obtain ⟨C,_,b,c⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range K K Kc Kconv id
    u us α 1 α₀ α₁ zero_le_one (fun _ X=>X) diam (fun _ _ _ _=>by simp)
  have uc : Continuous (fun x : K=>u x.val) := continuousOn_iff_continuous_restrict.mp
    (fun x X=>(us x X).continuousAt.continuousWithinAt)
  let U := actualGraphHolderBundle α (fun x : K=>u x.val) uc C C
    (fun x=>b x.val x.property) (fun x y=>by
      change |u x.val-u y.val|≤C*dist x.val y.val^α
      rw [dist_eq_norm]
      exact c x.val x.property y.val y.property)
  exact ⟨U,fun _=>rfl⟩

private theorem actualGraph_fderiv_real_operator_norm_bounded_by_its_actual_derivative_value
    (F : ℝ→ℝ) (t D ε : ℝ) (e : 0≤ε)
    (d : HasDerivAt F D t) (b : |D|≤ε) : ‖fderiv ℝ F t‖≤ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ e
  intro v
  have H : fderiv ℝ F t v=v • D := by
    conv_lhs => rw [show v=v • (1:ℝ) by simp]
    rw [map_smul]
    congr 1
    rw [d.hasFDerivAt.fderiv]
    simp
  rw [H,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg v)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 0 in
/-- On a true compact convex spatial core the restriction of
a jointly smooth coefficient to the actual parameter fibres
has the strict derivative in the very same Hölder norm of
the nonlinear equation. In particular the horizontal rank
family need not be a polynomial ADM shear: continuity of
the genuine mixed derivative controls the spatial Hölder
seminorm of the two-parameter remainder. -/
theorem actualGraph_the_original_joint_smooth_physical_coefficient_is_a_strict_Holder_parameter_family
    (K : Set SpaceModel) (Kc : IsCompact K) (Kconv : Convex ℝ K)
    (diam : ∀ x∈K,∀ y∈K,‖x-y‖≤1)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (s r : ℝ) (r₀ : 0<r) (F : (ℝ×SpaceModel)→ℝ)
    (O : Set (ℝ×SpaceModel)) (Oo : IsOpen O)
    (sub : Icc (s-r) (s+r)×ˢK⊆O) (FS : ContDiffOn ℝ ∞ F O) :
    ∃ (V : ℝ→actualGraphHolderSubmodule K α) (L : actualGraphHolderSubmodule K α),
      (∀ t∈Icc (s-r) (s+r),∀ x : K,(V t).val.1 x=F (t,x.val)) ∧
      (∀ x : K,L.val.1 x=fderiv ℝ F (s,x.val) (1,0)) ∧
      HasStrictFDerivAt V ((ContinuousLinearMap.id ℝ ℝ).smulRight L) s := by
  classical
  let I := Icc (s-r) (s+r)
  let A : (ℝ×SpaceModel)→ℝ := fun z=>fderiv ℝ F z (1,0)
  let H := fderiv ℝ (fderiv ℝ F)
  let Pₜ : ℝ→L[ℝ](ℝ×SpaceModel) := ContinuousLinearMap.inl ℝ ℝ SpaceModel
  let Pₓ : SpaceModel→L[ℝ](ℝ×SpaceModel) := ContinuousLinearMap.inr ℝ ℝ SpaceModel
  let E := ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×SpaceModel)
  have sI : s∈I := ⟨by linarith only [r₀],by linarith only [r₀]⟩
  have F₁ : ContDiffOn ℝ ∞ (fderiv ℝ F) O :=
    FS.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have A₁ : ContDiffOn ℝ ∞ A O := F₁.clm_apply contDiffOn_const
  have H₁ : ContDiffOn ℝ ∞ H O := F₁.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have ywrite (t : ℝ) (x : SpaceModel) :
      HasFDerivAt (fun y : SpaceModel=>(t,y)) Pₓ x :=
    (hasFDerivAt_const (c:=t) x).prodMk (hasFDerivAt_id x)
  have twrite (t : ℝ) (x : SpaceModel) : HasFDerivAt (fun b : ℝ=>(b,x)) Pₜ t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (c:=x) t)
  have bundle (t : ℝ) (T : t∈I) :
      ∃ v : actualGraphHolderSubmodule K α,∀ x : K,v.val.1 x=F (t,x.val) := by
    refine actualGraph_compact_smooth_scalar_is_its_same_physical_Holder_atom K Kc Kconv diam α α₀ α₁ (fun y=>F (t,y)) ?_
    intro x X
    exact ((FS.contDiffAt (Oo.mem_nhds (sub ⟨T,X⟩))).of_le (by simp)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt
  let V (t : ℝ) : actualGraphHolderSubmodule K α := if T : t∈I then Classical.choose (bundle t T) else 0
  have read (t : ℝ) (T : t∈I) (x : K) : (V t).val.1 x=F (t,x.val) := by
    simp only [V,dif_pos T]
    exact Classical.choose_spec (bundle t T) x
  obtain ⟨L,Lread⟩ := actualGraph_compact_smooth_scalar_is_its_same_physical_Holder_atom K Kc Kconv diam
    α α₀ α₁ (fun y=>A (s,y))
    (fun x X=>((A₁.contDiffAt (Oo.mem_nhds (sub ⟨sI,X⟩))).of_le (by simp)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt)
  refine ⟨V,L,read,Lread,?_⟩
  have AC := ((isCompact_Icc : IsCompact I).prod Kc).uniformContinuousOn_of_continuous
    (A₁.continuousOn.mono sub)
  have HC := ((isCompact_Icc : IsCompact I).prod Kc).uniformContinuousOn_of_continuous
    (H₁.continuousOn.mono sub)
  apply HasStrictFDerivAt.of_isLittleO
  apply isLittleO_iff.mpr
  intro ε ε₀
  obtain ⟨a,a₀,AA⟩ := Metric.uniformContinuousOn_iff.mp AC ε ε₀
  obtain ⟨b,b₀,BB⟩ := Metric.uniformContinuousOn_iff.mp HC ε ε₀
  let d := min r (min (a/2) (b/2))
  have d₀ : 0<d := lt_min r₀ (lt_min (half_pos a₀) (half_pos b₀))
  let J := Icc (s-d) (s+d)
  have JI : J⊆I := by
    intro t T
    have dr : d≤r := min_le_left _ _
    exact ⟨by linarith only [dr,T.1],by linarith only [dr,T.2]⟩
  have JA (t : ℝ) (T : t∈J) : dist t s<a := by
    rw [Real.dist_eq,abs_lt]
    have da : d≤a/2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith only [T.1,da,a₀],by linarith only [T.2,da,a₀]⟩
  have JB (t : ℝ) (T : t∈J) : dist t s<b := by
    rw [Real.dist_eq,abs_lt]
    have db : d≤b/2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith only [T.1,db,b₀],by linarith only [T.2,db,b₀]⟩
  have ap (t : ℝ) (T : t∈J) (x : SpaceModel) (X : x∈K) : |A (t,x)-A (s,x)|≤ε := by
    rw [←Real.dist_eq]
    exact (AA (t,x) ⟨JI T,X⟩ (s,x) ⟨sI,X⟩ (by rw [dist_prod_same_right]; exact JA t T)).le
  have bp (t : ℝ) (T : t∈J) (x : SpaceModel) (X : x∈K) : ‖H (t,x)-H (s,x)‖≤ε := by
    have z : dist (H (t,x)) (H (s,x))≤ε :=
      (BB (t,x) ⟨JI T,X⟩ (s,x) ⟨sI,X⟩ (by rw [dist_prod_same_right]; exact JB t T)).le
    have E' : dist (H (t,x)) (H (s,x))=‖H (t,x)-H (s,x)‖ :=
      @dist_eq_norm ((ℝ×SpaceModel)→L[ℝ]((ℝ×SpaceModel)→L[ℝ]ℝ)) _ _ _
    exact E' ▸ z
  have Fd (t : ℝ) (T : t∈I) (x : SpaceModel) (X : x∈K) :
      HasDerivAt (fun t=>F (t,x)) (A (t,x)) t :=
    ((((FS.contDiffAt (Oo.mem_nhds (sub ⟨T,X⟩))).differentiableAt (by simp)).hasFDerivAt).comp t
      (twrite t x)).hasDerivAt
  have Ad (t : ℝ) (T : t∈I) (x : SpaceModel) (X : x∈K) :
      HasFDerivAt (fun x=>A (t,x)) (E.comp ((H (t,x)).comp Pₓ)) x :=
    E.hasFDerivAt.comp x
      (((F₁.contDiffAt (Oo.mem_nhds (sub ⟨T,X⟩))).differentiableAt (by simp)).hasFDerivAt.comp x (ywrite t x))
  have Ap (t : ℝ) (T : t∈J) (x y : SpaceModel) (X : x∈K) (Y : y∈K) :
      |(A (t,x)-A (s,x))-(A (t,y)-A (s,y))|≤ε*‖x-y‖ := by
    let M : SpaceModel→ℝ := fun x=>A (t,x)-A (s,x)
    let D (x : SpaceModel) := E.comp ((H (t,x)-H (s,x)).comp Pₓ)
    have D' (x : SpaceModel) (X : x∈K) : HasFDerivAt M (D x) x := by
      have d := (Ad t (JI T) x X).sub (Ad s sI x X)
      convert d using 1
      ext u
      simp only [D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub]
    have Db (x : SpaceModel) (X : x∈K) : ‖fderiv ℝ M x‖≤ε := by
      rw [(D' x X).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ ε₀.le
      intro u
      change ‖((H (t,x)-H (s,x)) (0,u)) (1,0)‖≤ε*‖u‖
      calc
        _≤‖(H (t,x)-H (s,x)) (0,u)‖*‖((1,0):ℝ×SpaceModel)‖ :=
          ((H (t,x)-H (s,x)) (0,u)).le_opNorm _
        _≤‖H (t,x)-H (s,x)‖*‖((0,u):ℝ×SpaceModel)‖*‖((1,0):ℝ×SpaceModel)‖ :=
          mul_le_mul_of_nonneg_right ((H (t,x)-H (s,x)).le_opNorm _) (norm_nonneg _)
        _=‖H (t,x)-H (s,x)‖*‖u‖ := by simp [Prod.norm_def]
        _≤_ := mul_le_mul_of_nonneg_right (bp t T x X) (norm_nonneg _)
    rw [←Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x X=>(D' x X).differentiableAt) Db
      (show Convex ℝ K from Kconv) Y X
  let R (t q : ℝ) (x : SpaceModel) := F (t,x)-F (q,x)-(t-q)*A (s,x)
  have rb (t q : ℝ) (T : t∈J) (Q : q∈J) (x : SpaceModel) (X : x∈K) :
      |R t q x|≤ε*‖t-q‖ := by
    let u (t : ℝ) := F (t,x)-t*A (s,x)
    have d (t : ℝ) (T : t∈J) : HasDerivAt u (A (t,x)-A (s,x)) t :=
      (Fd t (JI T) x X).sub (by simpa using (hasDerivAt_id' t).mul_const (A (s,x)))
    have D (v : ℝ) (V : v∈J) : ‖fderiv ℝ u v‖≤ε :=
      actualGraph_fderiv_real_operator_norm_bounded_by_its_actual_derivative_value u v
        (A (v,x)-A (s,x)) ε ε₀.le (d v V) (ap v V x X)
    have E : R t q x=u t-u q := by dsimp only [R,u]; ring
    rw [E,←Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z Z=>(d z Z).differentiableAt) D
      (convex_Icc _ _) Q T
  have rh (t q : ℝ) (T : t∈J) (Q : q∈J) (x y : SpaceModel) (X : x∈K) (Y : y∈K) :
      |R t q x-R t q y|≤(ε*‖t-q‖)*dist x y^α := by
    let u (t : ℝ) := F (t,x)-F (t,y)-t*(A (s,x)-A (s,y))
    have d (t : ℝ) (T : t∈J) :
        HasDerivAt u ((A (t,x)-A (s,x))-(A (t,y)-A (s,y))) t := by
      have D := ((Fd t (JI T) x X).sub (Fd t (JI T) y Y)).sub
        ((hasDerivAt_id' t).mul_const (A (s,x)-A (s,y)))
      convert D using 1 <;> simp [u] <;> ring
    have D (v : ℝ) (V : v∈J) : ‖fderiv ℝ u v‖≤ε*‖x-y‖ :=
      actualGraph_fderiv_real_operator_norm_bounded_by_its_actual_derivative_value u v _ _
        (mul_nonneg ε₀.le (norm_nonneg _)) (d v V) (Ap v V x y X Y)
    have P := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z Z=>(d z Z).differentiableAt) D
      (convex_Icc _ _) Q T
    have E : R t q x-R t q y=u t-u q := by dsimp only [R,u]; ring
    rw [E,←Real.norm_eq_abs,dist_eq_norm]
    exact P.trans (by
      rw [show ε*‖x-y‖*‖t-q‖=(ε*‖t-q‖)*‖x-y‖ by ring]
      exact mul_le_mul_of_nonneg_left
        (actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α (norm_nonneg _) (diam x X y Y) α₀ α₁)
        (mul_nonneg ε₀.le (norm_nonneg _)))
  have JN : J∈𝓝 s := Icc_mem_nhds (sub_lt_self _ d₀) (lt_add_of_pos_right _ d₀)
  have first : ∀ᶠ z : ℝ×ℝ in 𝓝 (s,s),z.1∈J :=
    continuous_fst.continuousAt.tendsto.eventually JN
  have second : ∀ᶠ z : ℝ×ℝ in 𝓝 (s,s),z.2∈J :=
    continuous_snd.continuousAt.tendsto.eventually JN
  filter_upwards [first,second] with z T Q
  let Z := V z.1-V z.2-((ContinuousLinearMap.id ℝ ℝ).smulRight L) (z.1-z.2)
  have Eq (x : K) : Z.val.1 x=R z.1 z.2 x.val := by
    change (V z.1).val.1 x-(V z.2).val.1 x-(z.1-z.2)*L.val.1 x=_
    rw [read _ (JI T),read _ (JI Q),Lread]
  let D := ε*‖z.1-z.2‖
  have D₀ : 0≤D := mul_nonneg ε₀.le (norm_nonneg _)
  have N := actualGraphHolderPointwise_norm_from_same_prices α Z D D D₀ D₀
    (fun x=>by rw [Eq]; exact rb z.1 z.2 T Q x.val x.property)
    (fun x y=>by rw [Eq,Eq]; exact rh z.1 z.2 T Q x.val y.val x.property y.property)
  simpa only [D,Z,max_self] using N

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_the_original_joint_smooth_physical_coefficient_is_a_strict_Holder_parameter_family

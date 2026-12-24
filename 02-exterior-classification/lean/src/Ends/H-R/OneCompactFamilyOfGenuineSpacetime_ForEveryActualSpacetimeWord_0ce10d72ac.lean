import TOD4_GRAPH_FACE_ACTUAL_FLAT_RADIAL_PRICE_R3
import C30RSeatEndsTheSameClosedParameterFamilyOfActualPositiveWedgeBoostsPaysOneAllOrderQuadraticAndLinearCoframeBudgetOnEachCompactMaterialCorner
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
local notation "E" => SpaceTimeModel

private theorem realPartialInTheSameRoom (F:ℝ×E→ℝ)(p:ℝ×E)
 (hf:ContDiffAt ℝ ∞ F p) (v:ℝ×E→E)(hv:ContDiffAt ℝ ∞ v p):
 ContDiffAt ℝ ∞ (fun w:ℝ×E=>fderiv ℝ (fun x:E=>F (w.1,x)) w.2 (v w)) p:=by
 let f:=fun (w:ℝ×E)(x:E)=>F (w.1,x)
 have h:ContDiffAt ℝ ∞ (Function.uncurry f) (p,p.2):=
   hf.comp (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
 have df:ContDiffAt ℝ ∞ (fun w:ℝ×E=>fderiv ℝ (f w) w.2) p:=
   h.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)
 exact df.clm_apply hv

private theorem jointPartialWords (f:ℝ→E→ℝ) (p:ℝ×E)
 (h:ContDiffAt ℝ ∞ (fun w:ℝ×E=>f w.1 w.2) p)(I:List Ix4):
 ContDiffAt ℝ ∞ (fun w:ℝ×E=>actualFaceAxisWord actualFaceAmbientAxis I (f w.1) w.2) p:=by
 induction I with
 | nil=>exact h
 | cons i I ih=>
   exact realPartialInTheSameRoom (fun w:ℝ×E=>actualFaceAxisWord actualFaceAmbientAxis I (f w.1) w.2) p ih (fun _=>actualFaceAmbientAxis i) contDiffAt_const

set_option maxHeartbeats 1400000 in
theorem all_normal_radial_powers_of_every_spatial_and_two_normal_derivative_word_of_a_smooth_flat_family_on_a_true_compact_ball_are_uniform_over_the_whole_compact_parameter_family
 (S:Set ℝ)(sc:IsCompact S)(f:ℝ→E→ℝ)(O:Opens E)(K:Set E)(kc:IsCompact K)(convex:Convex ℝ K)(sub:K⊆O)
 (projection:∀z∈K,z-actualFaceNormalProjection z∈K)
 (smooth:∀s∈S,∀z∈O,ContDiffAt ℝ ∞ (fun w:ℝ×E=>f w.1 w.2) (s,z))
 (flat:∀s∈S,∀z∈K,actualGraphNormalRadius z=0→∀I:List Ix4,actualFaceAxisWord actualFaceAmbientAxis I (f s) z=0):
 ∀n:ℕ,∀ I:List Ix4,∃B≥0,∀s∈S,∀z∈K,|actualFaceAxisWord actualFaceAmbientAxis I (f s) z|≤B*(actualGraphNormalRadius z)^n:=by
  classical
  have spatial(s:ℝ)(hs:s∈S):ContDiffOn ℝ ∞ (f s) O:=by
    intro z hz
    let h:E→ℝ×E:=fun y=>(s,y)
    have q:ContDiffAt ℝ ∞ h z:=(contDiff_const.prodMk contDiff_id).contDiffAt
    have g:ContDiffAt ℝ ∞ (fun w:ℝ×E=>f w.1 w.2) (h z):=smooth s hs z hz
    exact (g.comp z q).contDiffWithinAt
  intro n
  induction n with
  | zero =>
    intro I
    let F:ℝ×E→ℝ:=fun w=>|actualFaceAxisWord actualFaceAmbientAxis I (f w.1) w.2|
    have fc:ContinuousOn F (S×ˢK):=by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact ((jointPartialWords f (s,z) (smooth s hs z (sub hz)) I).continuousAt.abs).continuousWithinAt
    obtain ⟨B,bd⟩:=(sc.prod kc).bddAbove_image fc
    refine ⟨max B 0,le_max_right _ _,?_⟩
    intro s hs z hz
    simpa only [pow_zero,mul_one,F] using (bd (mem_image_of_mem F (show (s,z)∈S×ˢK from ⟨hs,hz⟩))).trans (le_max_left B 0)
  | succ n ih =>
    intro I
    choose C Cp Cb using fun i : Ix4=>ih (i::I)
    let T := ∑ i : Ix4,C i
    have T₀ : 0≤T := Finset.sum_nonneg (fun i _=>Cp i)
    refine ⟨T,T₀,?_⟩
    intro s hs x hx
    let y := x-actualFaceNormalProjection x
    let d := actualFaceNormalProjection x
    let r := actualGraphNormalRadius x
    have yK : y∈K := projection x hx
    have yd : y+d=x := by dsimp only [y,d]; abel
    have py : actualFaceNormalProjection y=0 := by
      dsimp [y]
      rw [map_sub,actualFaceNormalProjection_idempotent,sub_self]
    have dy : actualFaceNormalProjection d=d := actualFaceNormalProjection_idempotent x
    have rz : actualGraphNormalRadius y=0 := by rw [←actualFaceNormalProjection_norm,py,norm_zero]
    have r₀ : 0≤r := Real.sqrt_nonneg _
    have rd : ‖d‖=r := actualFaceNormalProjection_norm x
    let γ := fun t : ℝ=>y+t • d
    let F := actualFaceAxisWord actualFaceAmbientAxis I (f s)
    have gK (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ t∈K := by
      have Z := convex yK hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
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
      have S := (actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I O (f s) (spatial s hs)).contDiffAt
        (O.isOpen.mem_nhds (sub (gK t ht)))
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
          have df := Cb i s hs (γ t) (gK t ht)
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
    have fy : F y=0 := flat s hs y yK rz I
    simpa only [Function.comp_apply,g0,g1,fy,sub_zero,Real.norm_eq_abs] using Fm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_normal_radial_powers_of_every_spatial_and_two_normal_derivative_word_of_a_smooth_flat_family_on_a_true_compact_ball_are_uniform_over_the_whole_compact_parameter_family

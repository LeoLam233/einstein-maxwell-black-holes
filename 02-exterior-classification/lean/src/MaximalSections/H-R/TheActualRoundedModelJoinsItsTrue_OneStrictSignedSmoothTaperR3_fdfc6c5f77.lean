import C30RTod5TheSameSignedRoundedEndAdmitsAStrictSmoothRadialBarrierWithItsActualPhysicalFluxR2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace EMClassification.Tod4
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

/-- Construct the smooth comparison current on the two actual copies of
one terminal radial model. The signed coordinate is zero at the same join.
Only the exact incoming model current is used; no extra pressure or
derivative is prescribed at the join. The same radial linear germ is
chosen by compactness of the interpolation interval. -/
theorem c30rTod5_the_true_power_current_has_one_smooth_strictly_decreasing_signed_extension_at_the_actual_join
    (R u v : ℝ) (u₀ : 0<u) (uv : u<v) (vR : v<R)
    (Q : ℝ→ℝ) (QS : ContDiffOn ℝ ∞ Q (Ioo (-R) R))
    (negQ : ∀ x∈Ico (0:ℝ) R,Q x<0)
    (dQ : ∀ x∈Ico (0:ℝ) R,deriv Q x<0) :
    ∃ ell>0,∃ q:ℝ→ℝ,
      ContDiffOn ℝ ∞ q (Ioo (-R) R) ∧
      (∀ x,q (-x)= -q x) ∧
      (∀ x∈Ioo (-R) R,deriv q x<0) ∧
      (∀ x,|x|≤u→q x= -(ell*x)) ∧
      (∀ x∈Ico v R,q x=Q x) ∧
      (∀ x∈Ico (0:ℝ) R, |q x|≤|Q x|) := by
  let O := Ioo (-R) R
  have R₀ : 0<R := u₀.trans (uv.trans vR)
  have v₀ : 0<v := u₀.trans uv
  have vo : IsOpen O := isOpen_Ioo
  have sub : Icc (0:ℝ) v⊆O := fun _ X=>⟨(neg_lt_zero.mpr R₀).trans_le X.1,X.2.trans_lt vR⟩
  obtain ⟨k,kI,km⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) v)).exists_isMaxOn
    ⟨0,le_rfl,v₀.le⟩ (QS.continuousOn.mono sub)
  have bk : Q k<0 := negQ k ⟨kI.1,kI.2.trans_lt vR⟩
  let ell := -Q k/(v+1)
  have ell₀ : 0<ell := div_pos (neg_pos.mpr bk) (by positivity)
  let l := fun t:ℝ=> -(ell*t)
  let c := fun t:ℝ=>Real.smoothTransition ((t-u)/(v-u))
  let F := fun t:ℝ=>(1-c t)*l t+c t*Q t
  let q := fun t:ℝ=>F t-F (-t)-l t
  have b₀ : 0<v-u := sub_pos.mpr uv
  have no (s : ℝ) (S : s∈O) : -s∈O := ⟨by linarith only [S.2],by linarith only [S.1]⟩
  have ls : ContDiff ℝ ∞ l := (contDiff_const.mul contDiff_id).neg
  have cs : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (v-u))
  have fs : ContDiffOn ℝ ∞ F O :=
    ((contDiffOn_const.sub cs.contDiffOn).mul ls.contDiffOn).add (cs.contDiffOn.mul QS)
  have qS : ContDiffOn ℝ ∞ q O :=
    (fs.sub (fs.comp (contDiff_id.neg.contDiffOn) no)).sub ls.contDiffOn
  have odd (x : ℝ) : q (-x)= -q x := by
    dsimp only [q,l,neg_neg]
    ring
  have cz (x : ℝ) (X : x≤u) : c x=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr X) b₀.le)
  have co (x : ℝ) (X : v≤x) : c x=1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ b₀).2
    linarith only [X]
  have fz (x : ℝ) (X : x≤u) : F x=l x := by dsimp only [F]; rw [cz x X]; ring
  have fo (x : ℝ) (X : v≤x) : F x=Q x := by dsimp only [F]; rw [co x X]; ring
  have posEq (x : ℝ) (X : -u≤x) : q x=F x := by
    have negX : -x≤u := by linarith only [X]
    dsimp only [q]
    rw [fz (-x) negX]
    dsimp only [l]
    ring
  have cMono : Monotone c := fun _ _ h=>Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h u) b₀.le)
  have dl (x : ℝ) : HasDerivAt l (-ell) x := by
    unfold l
    simpa only [mul_one,id_eq] using (((hasDerivAt_id x).const_mul ell).fun_neg)
  have read (s : ℝ) (X : s∈Icc (0:ℝ) v) : Q s≤l s := by
    have h : Q s≤Q k := km X
    have eq : ell*(v+1)= -Q k := (div_mul_cancel₀ _ (by positivity : v+1≠0))
    have j := mul_le_mul_of_nonneg_left (show s≤v+1 by linarith only [X.2]) ell₀.le
    dsimp only [l]
    linarith only [h,j,eq]
  have qDiff (x : ℝ) (X : x∈O) : DifferentiableAt ℝ q x :=
    (qS.contDiffAt (vo.mem_nhds X)).differentiableAt (by simp)
  have Dpos (x : ℝ) (X : x∈Ico (0:ℝ) R) :
      deriv q x<0 ∧ |q x|≤|Q x| := by
    have xo : x∈O := ⟨(neg_lt_zero.mpr R₀).trans_le X.1,X.2⟩
    have pr : q=ᶠ[𝓝 x] F := by
      filter_upwards [lt_mem_nhds ((neg_lt_zero.mpr u₀).trans_le X.1)] with y Y
      exact posEq y Y.le
    have E := posEq x ((neg_nonpos.mpr u₀.le).trans X.1)
    rw [pr.deriv_eq,E]
    by_cases U : x<u
    · have g : F=ᶠ[𝓝 x] l := by
        filter_upwards [gt_mem_nhds U] with y Y
        exact fz y Y.le
      rw [g.deriv_eq,(dl x).deriv,fz x U.le]
      have ls : l x≤0 := neg_nonpos.mpr (mul_nonneg ell₀.le X.1)
      have z : x∈Icc (0:ℝ) v := ⟨X.1,(U.trans uv).le⟩
      rw [abs_of_nonpos ls,abs_of_neg (negQ x X)]
      exact ⟨neg_neg_of_pos ell₀,neg_le_neg (read x z)⟩
    by_cases V : v<x
    · have g : F=ᶠ[𝓝 x] Q := by
        filter_upwards [lt_mem_nhds V] with y Y
        exact fo y Y.le
      rw [g.deriv_eq,fo x V.le]
      exact ⟨dQ x X,le_rfl⟩
    have cd : HasDerivAt c (deriv c x) x :=
      (cs.differentiable (by simp) x).hasDerivAt
    have pd : HasDerivAt Q (deriv Q x) x :=
      ((QS.contDiffAt (vo.mem_nhds xo)).differentiableAt (by simp)).hasDerivAt
    obtain ⟨df,sig,QL,QL'⟩ :=
      c30rTod5_the_actual_rounded_model_current_has_one_strict_smooth_join_to_its_true_power_current
        c l Q x (deriv c x) (-ell) (deriv Q x) cd (dl x) pd
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        cMono.deriv_nonneg (neg_neg_of_pos ell₀) (dQ x X)
        (read x ⟨X.1,le_of_not_gt V⟩)
    have ls : l x≤0 := neg_nonpos.mpr (mul_nonneg ell₀.le X.1)
    have fc : F x≤0 := (show F x≤l x from QL').trans ls
    rw [df.deriv,abs_of_nonpos fc,abs_of_neg (negQ x X)]
    exact ⟨sig,neg_le_neg QL⟩
  refine ⟨ell,ell₀,q,qS,odd,?_,?_,?_,fun x X=>(Dpos x X).2⟩
  · intro x X
    by_cases P : 0≤x
    · exact (Dpos x ⟨P,X.2⟩).1
    have xn := no x X
    have N := (Dpos (-x) ⟨neg_nonneg.mpr (le_of_not_ge P),xn.2⟩).1
    have J : HasDerivAt (fun z:ℝ=> -z) (-1) x := (hasDerivAt_id x).neg
    have C := (qDiff (-x) xn).hasDerivAt.comp x J
    have eq : q ∘ (fun z:ℝ=> -z) = fun z=> -q z := funext odd
    rw [eq] at C
    have ds := C.unique (qDiff x X).hasDerivAt.neg
    linarith only [ds,N]
  · intro x X
    obtain ⟨xl,xu⟩ := abs_le.mp X
    rw [posEq x xl,fz x xu]
  · intro x X
    have xp : -u≤x := (neg_nonpos.mpr u₀.le).trans (v₀.le.trans X.1)
    rw [posEq x xp,fo x X.1]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_power_current_has_one_smooth_strictly_decreasing_signed_extension_at_the_actual_join
import C30RSeatEndsTheSameUntruncatedPhysicalHarmonicReceiptSuppliesOneActualMetricMaxwellAndTwistJetStateWithTheTwoDifferentAFWordWeightsR2
import C30RSeat03SharpSlots

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

abbrev AFOriginalFields:=AFPhysicalHarmonicSlots→ℝ
def originalHarmonicSharpState (t:ℝ×AFOriginalFields): C30RAFRankState:=
  (t.1,(originalPhysicalAFBookMetric t.2 0 0+1,originalPhysicalAFBookU t.2))
def originalHarmonicSharpRoom:Set (ℝ×AFOriginalFields):=
  {t|0<t.1 ∧ 0<c30rAFSharpQ (originalHarmonicSharpState t) ∧ 0<c30rAFSharpD (originalHarmonicSharpState t)}
def originalHarmonicRegularAFEntry (ij:Option (Ix3×Ix3)) (t:ℝ×AFOriginalFields):ℝ:=
  let g:=originalPhysicalAFBookMetric t.2
  let A:=c30rAFSharpFactors (originalHarmonicSharpState t)
  match ij with
  | none=>A 1*g 0 0
  | some (i,j)=>A 0*g i.succ j.succ-A 3*(g i.succ 0)*(g j.succ 0)
def originalHarmonicFastMixedAFFactor (t:ℝ×AFOriginalFields):ℝ:=c30rAFSharpFactors (originalHarmonicSharpState t) 2

private theorem smooth_true_book (i j:Ix4):ContDiff ℝ ∞ (fun h:AFOriginalFields=>originalPhysicalAFBookMetric h i j):=
  contDiff_const.add (show AFOriginalFields→L[ℝ]ℝ from ContinuousLinearMap.proj (some (Sum.inl (i,j)))).contDiff
private theorem smooth_true_U:ContDiff ℝ ∞ originalPhysicalAFBookU:=by
  let realF:=fun h:AFOriginalFields=> -originalPhysicalAFBookMetric h 0 0-(h (some (Sum.inr false)))^2-(h (some (Sum.inr true)))^2
  have el(i:AFPhysicalHarmonicSlots):ContDiff ℝ ∞ (fun h:AFOriginalFields=>h i):=(show AFOriginalFields→L[ℝ]ℝ from ContinuousLinearMap.proj i).contDiff
  have rf:ContDiff ℝ ∞ realF:=((smooth_true_book 0 0).neg.sub ((el _).pow 2)).sub ((el _).pow 2)
  have time:ContDiff ℝ ∞ (fun h:AFOriginalFields=>h none):=el none
  have hform:originalPhysicalAFBookU=(fun h:AFOriginalFields=>(1-((realF h:ℂ)+Complex.I*(h none:ℂ)))/2):=by
    funext h
    have e:(⟨realF h,h none⟩:ℂ)=(realF h:ℂ)+Complex.I*(h none:ℂ):=by apply Complex.ext <;> simp
    change (1-(⟨realF h,h none⟩:ℂ))/2=_;rw [e]
  rw [hform];exact (contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp rf).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp time)))).div_const 2

private theorem smooth_factors :
    IsOpen {v:C30RAFRankState|0<v.1 ∧ 0<c30rAFSharpQ v ∧ 0<c30rAFSharpD v} ∧
    ContDiffOn ℝ ∞ c30rAFSharpFactors {v:C30RAFRankState|0<v.1 ∧ 0<c30rAFSharpQ v ∧ 0<c30rAFSharpD v}:=by
  let O := {v : C30RAFRankState | 0<v.1 ∧ 0<c30rAFSharpQ v ∧ 0<c30rAFSharpD v}
  have qC : ContDiff ℝ ∞ c30rAFSharpQ := by unfold c30rAFSharpQ; fun_prop
  have zC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2) := contDiff_snd.comp contDiff_snd
  have reC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2.re) := Complex.reCLM.contDiff.comp zC
  have imC : ContDiff ℝ ∞ (fun v : C30RAFRankState=>v.2.2.im) := Complex.imCLM.contDiff.comp zC
  have dC : ContDiff ℝ ∞ c30rAFSharpD := by unfold c30rAFSharpD; fun_prop
  have oo : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const qC.continuous).inter (isOpen_lt continuous_const dC.continuous))
  have sF : ContDiffOn ℝ ∞ (fun v : C30RAFRankState=>v.1) O := contDiff_fst.contDiffOn
  have qF := qC.contDiffOn (s:=O)
  have dF := dC.contDiffOn (s:=O)
  have nd (v : C30RAFRankState) (h : v∈O) : v.1^2≠0 := pow_ne_zero _ h.1.ne'
  have ns (v : C30RAFRankState) (h : v∈O) : 2*v.1≠0 := mul_ne_zero (by norm_num) h.1.ne'
  have nq (v : C30RAFRankState) (h : v∈O) : c30rAFSharpQ v≠0 := h.2.1.ne'
  have da := dF.div (sF.pow 2) nd
  have qa := qF.div (contDiffOn_const.mul sF) ns
  have logd := da.log (fun v h=>(div_pos h.2.2 (sq_pos_of_pos h.1)).ne')
  have logq := qa.log (fun v h=>(div_pos h.2.1 (mul_pos (by norm_num) h.1)).ne')
  have aF : ContDiffOn ℝ ∞ c30rAFSharpA O := ((logd.add (contDiffOn_const.mul logq)).div_const 3).exp
  have F : ContDiffOn ℝ ∞ c30rAFSharpFactors O := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact aF
    · exact aF.mul (((contDiffOn_const.mul sF).div qF nq).pow 2)
    · exact ((aF.mul (contDiffOn_const.mul sF)).mul (contDiffOn_const.add sF)).div (qF.pow 2)
        (fun v h=>pow_ne_zero 2 (nq v h))
    · have dtt : ContDiffOn ℝ ∞ (fun v : C30RAFRankState=>v.2.1) O :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      exact (((aF.mul (contDiffOn_const.sub sF)).mul
        ((contDiffOn_const.add (contDiffOn_const.mul sF)).add ((contDiffOn_const.sub sF).mul dtt)))).div
        (qF.pow 2) (fun v h=>pow_ne_zero 2 (nq v h))
  exact ⟨oo,F⟩

theorem the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization:
    IsOpen originalHarmonicSharpRoom ∧ (∀s>0,(s,(0:AFOriginalFields))∈originalHarmonicSharpRoom) ∧
    (∀ij,ContDiffOn ℝ ∞ (originalHarmonicRegularAFEntry ij) originalHarmonicSharpRoom) ∧
    ContDiffOn ℝ ∞ originalHarmonicFastMixedAFFactor originalHarmonicSharpRoom ∧
    (∀s>0,originalHarmonicRegularAFEntry none (s,0)=-1 ∧ ∀i j:Ix3,originalHarmonicRegularAFEntry (some (i,j)) (s,0)=if i=j then 1 else 0) ∧
    ∀t∈originalHarmonicSharpRoom, let g:=originalPhysicalAFBookMetric t.2
      let M:=c30rAFNormalizedSharpMatrix t.1 g (originalPhysicalAFBookU t.2)
      M 0 0=originalHarmonicRegularAFEntry none t ∧
        (∀i j:Ix3,M i.succ j.succ=originalHarmonicRegularAFEntry (some (i,j)) t) ∧
        ∀i:Ix3,M i.succ 0=originalHarmonicFastMixedAFFactor t*g i.succ 0:=by
  let V:Set C30RAFRankState:={v|0<v.1 ∧ 0<c30rAFSharpQ v ∧ 0<c30rAFSharpD v}
  have cs:ContDiff ℝ ∞ originalHarmonicSharpState:=
    contDiff_fst.prodMk ((((smooth_true_book 0 0).comp contDiff_snd).add contDiff_const).prodMk (smooth_true_U.comp contDiff_snd))
  obtain ⟨oo,fs⟩:=smooth_factors
  have op:IsOpen originalHarmonicSharpRoom:=oo.preimage cs.continuous
  have inside:MapsTo originalHarmonicSharpState originalHarmonicSharpRoom V:=fun _ h=>h
  have fac(i:Fin 4):ContDiffOn ℝ ∞ (fun t=>c30rAFSharpFactors (originalHarmonicSharpState t) i) originalHarmonicSharpRoom:=
    (show (Fin 4→ℝ)→L[ℝ]ℝ from ContinuousLinearMap.proj i).contDiff.comp_contDiffOn (fs.comp cs.contDiffOn inside)
  have raw(i j:Ix4):ContDiffOn ℝ ∞ (fun t:ℝ×AFOriginalFields=>originalPhysicalAFBookMetric t.2 i j) originalHarmonicSharpRoom:=
    ((smooth_true_book i j).comp contDiff_snd).contDiffOn
  have fp:originalPhysicalAFBookU (0:AFOriginalFields)=0:=by
    apply Complex.ext <;> norm_num [originalPhysicalAFBookU,originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply]
  have flat(s:ℝ):originalHarmonicSharpState (s,0)=(s,(0:(ℝ × ℂ))):=by
    simp [originalHarmonicSharpState,fp,originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply]
  have q0(s:ℝ):c30rAFSharpQ (s,(0:(ℝ × ℂ)))=2*s:=by simp [c30rAFSharpQ]
  have d0(s:ℝ):c30rAFSharpD (s,(0:(ℝ × ℂ)))=s^2:=by simp [c30rAFSharpD]
  have a0(s:ℝ)(sp:0<s):c30rAFSharpA (s,(0:(ℝ × ℂ)))=1:=by simp [c30rAFSharpA,q0,d0,sp.ne']
  refine ⟨op,?_,?_,fac 2,?_,?_⟩
  · intro s sp
    change 0<s ∧ 0<c30rAFSharpQ (originalHarmonicSharpState (s,0)) ∧ 0<c30rAFSharpD (originalHarmonicSharpState (s,0))
    rw [flat,q0,d0];exact ⟨sp,mul_pos (by norm_num) sp,sq_pos_of_pos sp⟩
  · rintro (_|⟨i,j⟩)
    · exact (fac 1).mul (raw 0 0)
    · exact ((fac 0).mul (raw _ _)).sub (((fac 3).mul (raw _ _)).mul (raw _ _))
  · intro s sp
    constructor
    · simp [originalHarmonicRegularAFEntry,flat,c30rAFSharpFactors,a0 s sp,q0,sp.ne',originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply]
    · intro i j
      by_cases eq:i=j <;> simp [originalHarmonicRegularAFEntry,flat,c30rAFSharpFactors,a0 s sp,q0,sp.ne',originalPhysicalAFBookMetric,originalRestFlatMetric,Matrix.diagonal_apply,eq] <;> fin_cases j <;> rfl
  · intro t h g M
    obtain ⟨t0,mix,sp⟩:=c30r_real_normalized_sharp_matrix_slots t.1 g (originalPhysicalAFBookU t.2) h.1 h.2.1
    exact ⟨t0,sp,mix⟩

#print axioms the_original_harmonic_book_makes_all_true_physical_sharp_coefficients_smooth_on_one_open_positive_Ernst_chamber_and_fixes_their_exact_flat_normalization
end
end EMClassification.C30RSeatEnds

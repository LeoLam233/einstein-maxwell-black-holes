import C30RSeatEndsActualTimeWindowIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace EMClassification.Tod4
open Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff Interval
open C30RSeatEnds
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- No new additive constant or primitive is chosen at the physical
edge. Extend a true scalar by its own value at one retained positive
radius and the regular *actual* radial component of its differential.
The integral uses the same real radial segment and the original
remaining coordinate columns. This can be applied to each real slot of
the original electromagnetic and corrected gravitational potentials. -/
theorem c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
    {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z][ProperSpace Z]
    (w r₀:ℝ)(r₀p:0<r₀)(r₀w:r₀<w)(O:Set Z)(Oo:IsOpen O)
    (u a:ℝ×Z→ℝ)
    (base:ContDiffOn ℝ ∞ (fun z:Z=>u (r₀,z)) O)
    (smooth:ContDiffOn ℝ ∞ a (Ioo (-w) w×ˢO))
    (own:∀r∈Ioo (0:ℝ) w,∀z∈O,HasDerivAt (fun r=>u (r,z)) (a (r,z)) r):
    ∃ U:ℝ×Z→ℝ,ContDiffOn ℝ ∞ U (Ioo (-w) w×ˢO) ∧
      EqOn U u (Ioo (0:ℝ) w×ˢO) ∧
      ∀z∈O,U (0,z)=u (r₀,z)-r₀*(∫t in (0:ℝ)..1,a (r₀+t*(0-r₀),z)) := by
  let S:=Ioo (-w) w×ˢO
  have so:IsOpen S:=isOpen_Ioo.prod Oo
  have wp:0<w:=r₀p.trans r₀w
  let L:((ℝ×Z)×ℝ)→ℝ×Z:=fun q=>(r₀+q.2*(q.1.1-r₀),q.1.2)
  have Ls:ContDiff ℝ ∞ L:=by unfold L;fun_prop
  have positive (z:ℝ×Z)(hz:z∈Ioo (0:ℝ) w×ˢO)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      L (z,t)∈Ioo (0:ℝ) w×ˢO:=by
    change (r₀+t*(z.1-r₀),z.2) ∈ Ioo (0:ℝ) w×ˢO
    have eq:r₀+t*(z.1-r₀)=(1-t)*r₀+t*z.1:=by ring
    have n₀:0≤1-t:=sub_nonneg.mpr ht.2
    have one:0<(1-t)*r₀+t*z.1:=by
      by_cases T:0<t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg n₀ r₀p.le) (mul_pos T hz.1.1)
      · have zero:t=0:=le_antisymm (le_of_not_gt T) ht.1
        simpa [zero] using r₀p
    have two:(1-t)*r₀+t*z.1<w:=by
      have h₁:=mul_nonneg n₀ (sub_nonneg.mpr r₀w.le)
      have h₂:=mul_nonneg ht.1 (sub_nonneg.mpr hz.1.2.le)
      have strictly:0<(1-t)*(w-r₀)+t*(w-z.1):=by
        by_cases T:0<t
        · exact add_pos_of_nonneg_of_pos h₁ (mul_pos T (sub_pos.mpr hz.1.2))
        · have zero:t=0:=le_antisymm (le_of_not_gt T) ht.1
          simpa [zero] using (sub_pos.mpr r₀w)
      nlinarith only [strictly]
    exact ⟨⟨by rw [eq];exact one,by rw [eq];exact two⟩,hz.2⟩
  have signed(z:ℝ×Z)(hz:z∈S)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):L (z,t)∈S:=by
    have eq:r₀+t*(z.1-r₀)=(1-t)*r₀+t*z.1:=by ring
    have n₀:0≤1-t:=sub_nonneg.mpr ht.2
    have plus:0<(1-t)*(r₀+w)+t*(z.1+w):=by
      by_cases T:0<t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg n₀ (add_nonneg r₀p.le wp.le))
          (mul_pos T (by linarith only [hz.1.1]))
      · have zero:t=0:=le_antisymm (le_of_not_gt T) ht.1
        simpa [zero] using add_pos r₀p wp
    have minus:0<(1-t)*(w-r₀)+t*(w-z.1):=by
      by_cases T:0<t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg n₀ (sub_nonneg.mpr r₀w.le))
          (mul_pos T (sub_pos.mpr hz.1.2))
      · have zero:t=0:=le_antisymm (le_of_not_gt T) ht.1
        simpa [zero] using (sub_pos.mpr r₀w)
    exact ⟨⟨by change -w<r₀+t*(z.1-r₀);rw [eq];nlinarith only [plus],
      by change r₀+t*(z.1-r₀)<w;rw [eq];nlinarith only [minus]⟩,hz.2⟩
  let R:ℝ×Z→ℝ:=fun z=>∫t in (0:ℝ)..1,a (L (z,t))
  have Rs:ContDiffOn ℝ ∞ R S:=
    sheet_native_smooth_parameter_integral_on_open 0 1 zero_le_one (fun q:((ℝ×Z)×ℝ)=>a (L q)) S so
      (fun z hz t ht=>((smooth _ (signed z hz t ht)).contDiffAt (so.mem_nhds (signed z hz t ht))).comp (z,t) Ls.contDiffAt)
  let U:ℝ×Z→ℝ:=fun z=>u (r₀,z.2)+(z.1-r₀)*R z
  have us:ContDiffOn ℝ ∞ U S:=
    (base.comp contDiff_snd.contDiffOn (fun _ hz=>hz.2)).add ((contDiff_fst.sub contDiff_const).contDiffOn.mul Rs)
  refine ⟨U,us,?_,?_⟩
  · intro z hz
    have hs:Icc (0:ℝ) 1=uIcc (0:ℝ) 1:=(uIcc_of_le zero_le_one).symm
    have der(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):
        HasDerivAt (fun t=>u (L (z,t))) ((z.1-r₀)*a (L (z,t))) t:=by
      have h:=positive z hz t (hs.symm ▸ ht)
      have F:HasDerivAt (fun t:ℝ=>r₀+t*(z.1-r₀)) (z.1-r₀) t:=by
        simpa using (((hasDerivAt_id' t).mul_const (z.1-r₀)).const_add r₀)
      have o:HasDerivAt (fun r:ℝ=>u (r,z.2)) (a (L (z,t))) (r₀+t*(z.1-r₀)) :=
        own (r₀+t*(z.1-r₀)) h.1 z.2 h.2
      have T:=HasDerivAt.comp t o F
      change HasDerivAt (fun t:ℝ=>u (L (z,t))) (a (L (z,t))*(z.1-r₀)) t at T
      simpa only [mul_comm] using T
    have g:Continuous (fun t:ℝ=>L (z,t)):=by dsimp [L];fun_prop
    have hA:ContinuousOn (fun t:ℝ=>a (L (z,t))) (Icc 0 1):=
      smooth.continuousOn.comp g.continuousOn (fun t ht=>signed z
        ⟨⟨(neg_lt_zero.mpr wp).trans hz.1.1,hz.1.2⟩,hz.2⟩ t ht)
    have gi:IntervalIntegrable (fun t:ℝ=>(z.1-r₀)*a (L (z,t))) volume 0 1:=by
      apply ContinuousOn.intervalIntegrable
      rw [←hs]
      exact continuousOn_const.mul hA
    have eu:=intervalIntegral.integral_eq_sub_of_hasDerivAt der gi
    rw [intervalIntegral.integral_const_mul] at eu
    have L1:L (z,1)=z:=by simp [L]
    have L0:L (z,0)=(r₀,z.2):=by simp [L]
    rw [L1,L0] at eu
    change u (r₀,z.2)+(z.1-r₀)*(∫t in (0:ℝ)..1,a (L (z,t)))=u z
    linarith only [eu]
  · intro z _
    simp only [U,R,L,zero_sub]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room

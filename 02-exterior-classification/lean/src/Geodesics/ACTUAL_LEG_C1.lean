import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A field along a closed parameter segment. Ordinary derivatives
exist even at the two endpoints. -/
structure LegC1 (f : ℝ → E) : Prop where
  diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t
  dcont : ContinuousOn (deriv f) (Icc (0:ℝ) 1)

namespace LegC1

variable {f g p : ℝ → E} {r : ℝ → ℝ}

theorem cont (h : LegC1 f) : ContinuousOn f (Icc (0:ℝ) 1) :=
  fun t ht => (h.diff t ht).continuousAt.continuousWithinAt

theorem mk' (hp : ContinuousOn p (Icc (0:ℝ) 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (p t) t) : LegC1 f :=
  ⟨fun t ht => (h t ht).differentiableAt,hp.congr (fun t ht => (h t ht).deriv)⟩

theorem const (v : E) : LegC1 (fun _ => v) :=
  mk' continuousOn_const (fun t _ => hasDerivAt_const t v)

theorem time : LegC1 (fun t : ℝ => t) :=
  mk' continuousOn_const (fun t _ => hasDerivAt_id' t)

theorem add (hf : LegC1 f) (hg : LegC1 g) : LegC1 (fun t => f t + g t) :=
  mk' (hf.dcont.add hg.dcont)
    (fun t ht => (hf.diff t ht).hasDerivAt.add (hg.diff t ht).hasDerivAt)

theorem sub (hf : LegC1 f) (hg : LegC1 g) : LegC1 (fun t => f t - g t) :=
  mk' (hf.dcont.sub hg.dcont)
    (fun t ht => (hf.diff t ht).hasDerivAt.sub (hg.diff t ht).hasDerivAt)

theorem smul (hr : LegC1 r) (hf : LegC1 f) : LegC1 (fun t => r t • f t) :=
  mk' ((hr.cont.smul hf.dcont).add (hr.dcont.smul hf.cont))
    (fun t ht => (hr.diff t ht).hasDerivAt.smul (hf.diff t ht).hasDerivAt)

theorem linear (x y : E) :
    LegC1 (fun t : ℝ => ((1:ℝ)-t) • x + t • y) :=
  (((const 1).sub time).smul (const x)).add (time.smul (const y))

theorem unique {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {u v : E}
    (h : EqOn f g (Icc (0:ℝ) 1))
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) : u = v := by
  have h' : HasDerivWithinAt f v (Icc (0:ℝ) 1) t :=
    hg.hasDerivWithinAt.congr h (h ht)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one _ ht) hf.hasDerivWithinAt h'

/-- Endpoint-compatible primitive of a continuous scalar cost on a
leg. Its derivative differs from the cost by one constant. -/
theorem pay {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (0:ℝ) 1)) (b₀ b₁ : ℝ) :
    ∃ f : ℝ → ℝ, LegC1 f ∧ f 0 = b₀ ∧ f 1 = b₁ ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (a t + (b₁ - b₀ - ∫ u in (0:ℝ)..1, a u)) t := by
  let d := b₁ - b₀ - ∫ u in (0:ℝ)..1, a u
  let b := fun s => a (ParallelIVP.clamp s).val
  have hb : Continuous b := (continuousOn_iff_continuous_domRestrict.mp ha).comp
    ParallelIVP.clamp_continuous
  have he : EqOn b a (Icc (0:ℝ) 1) := by
    intro s hs
    exact congrArg (fun r : ParallelIVP.Time => a r.val) (ParallelIVP.clamp_eq ⟨s,hs⟩)
  let f := fun t : ℝ => ((∫ u in (0:ℝ)..t, b u) + d*t) + b₀
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (a t + d) t := by
    have h : HasDerivAt (fun s => ∫ u in (0:ℝ)..s, b u) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
        (hb.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) hb.continuousAt
    have h' : HasDerivAt (fun u => d*u) d t := by simpa using (hasDerivAt_id' t).const_mul d
    rw [he ht] at h
    exact (h.add h').add_const b₀
  refine ⟨f,mk' (ha.add continuousOn_const) hd,by simp [f],?_,hd⟩
  have hi : (∫ u in (0:ℝ)..1, b u) = ∫ u in (0:ℝ)..1, a u :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one];exact he)
  unfold f d
  rw [hi]
  ring

end LegC1
end
end EMClassification
#print axioms EMClassification.LegC1.cont
#print axioms EMClassification.LegC1.mk'
#print axioms EMClassification.LegC1.const
#print axioms EMClassification.LegC1.time
#print axioms EMClassification.LegC1.add
#print axioms EMClassification.LegC1.sub
#print axioms EMClassification.LegC1.smul
#print axioms EMClassification.LegC1.linear
#print axioms EMClassification.LegC1.unique
#print axioms EMClassification.LegC1.pay

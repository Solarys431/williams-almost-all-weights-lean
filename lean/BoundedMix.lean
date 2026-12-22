module

public import EnoughGap
public import AfterClassLaw
public import StimeMixing

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem bounded_mix_proved {θ τ η β δ C : ℝ} (ht : 0 < τ) (ht1 : τ < 1)
    (he : 0 < η) (hs : τ+η < 1) (hd : 0 < δ) (hg : θ + 4*δ < τ)
    (hb : 1 < β+δ) (hb' : 1-β < η/8) : BoundedMix τ η θ C β := by
  have ty := Omega22.scale_atTop ht
  filter_upwards [Stime.stime_mixing (C:=C) (θ:=θ) (by linarith) ht ht1 he hs hb',
    ty.eventually_ge_atTop 1,ty.eventually (cap_lower hd),ty.eventually (cap_budget hd hb),
    ty.eventually (enough_gap (C:=C) hd hg)]
      with X h hY hK hcap hgap
  intro Y a q M inst P pool hm hu rows hN hq
  have hy : 1 ≤ Y := hY
  have hP : 0 < P.card := by
    have hp : (0:ℝ) < Y := by exact_mod_cast hy
    exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hN)
  obtain ⟨hr,hr1,hcost⟩ := radius_terms hK.1
  obtain ⟨T,htp,hhalf,hsep⟩ := choose_pruned hu rows hr.le hr1 (hcap P.card hN) hP hcost
  let D := Fintype.card (subgroupAt M T)
  have hD1 : 1 ≤ D := Fintype.card_pos
  have hD2 : D ≤ 2*q^2 := (group_card (m:=M) T).trans
    (Nat.mul_le_mul_left _ (hm.le.trans (Nat.sub_le _ _)))
  obtain ⟨hp,hp2,hlog,hsize,htail⟩ :=
    h P.card T.card q D hN (by linarith only [hhalf]) hq hD1 hD2
  have hn : (0:ℝ) < T.card := by
    have hh : (0:ℝ) < P.card := by exact_mod_cast hP
    linarith only [hh,hhalf]
  have eq : modulus q a = (M:ℤ) := by rw [hm]; exact Scarto.modulus_eq pool
  refine ⟨mkMix T (Scarto.pool_sub pool htp) hq eq (fun p hh => hu p (htp hh))
    (div_nonneg hr.le (Nat.cast_nonneg _)) hp hp2 hsep ?_ hlog hsize htail
    (hgap q D pool.prime.one_lt hD1 hD2 hq)⟩
  exact mul_div_cancel₀ _ hn.ne'

#print axioms bounded_mix_proved
end
end Korselt.Almost

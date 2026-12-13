import OMAReductions.R_oeis_a111364_R1
import Mathlib

/-! Explicit positive witnesses for every zero count from 0 through 600. -/

namespace ZeroCounts
open Finset OMA.S_oeis_a111364 OMA.R_oeis_a111364_R1

def scan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n = 0 then 0 else scan b fuel (n / b) + if n % b = 0 then 1 else 0

theorem scan_eq (b : ℕ) (hb : 2 ≤ b) (fuel n : ℕ) (hle : n ≤ fuel) :
    scan b fuel n = (Nat.digits b n).count 0 := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this, scan]
  | succ fuel ih =>
    by_cases hz : n = 0
    · simp [hz, scan]
    have := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hb
    rw [scan, if_neg hz, ih _ (by omega), Nat.digits_eq_cons_digits_div hb hz,
      List.count_cons]
    simp

def total (n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total n r i + ((if 2 ≤ i+1 then scan (i+1) n n else 0) +
      if n % (i+1) = 0 ∧ r < n / (i+1) then 1 else 0)

theorem total_eq (n r j : ℕ) :
    total n r j = ∑ b ∈ Icc 1 j,
      ((if 2 ≤ b then (Nat.digits b n).count 0 else 0) +
        if b ∣ n ∧ r < n / b then 1 else 0) := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total, ih, sum_Icc_succ_top (by omega : 1 ≤ j+1)]
    by_cases hb : 2 ≤ j+1
    · simp only [if_pos hb, scan_eq _ hb n n le_rfl, Nat.dvd_iff_mod_eq_zero]
    · simp only [if_neg hb, Nat.dvd_iff_mod_eq_zero]

/-- A bounded segment of the scan. Break the evaluation at intervals of 128
so that the kernel never needs a stack frame for every base at once. -/
def segment (n r a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => segment n r a i + ((if 2 ≤ a+i+1 then scan (a+i+1) n n else 0) +
      if n % (a+i+1) = 0 ∧ r < n / (a+i+1) then 1 else 0)

theorem segment_eq (n r a i : ℕ) :
    total n r a + segment n r a i = total n r (a+i) := by
  induction i with
  | zero => simp [segment]
  | succ i ih =>
    rw [segment, ← Nat.add_assoc, ih, ← Nat.add_assoc a, total]

def blocks (n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => blocks n r i + segment n r (128*i) 128

theorem blocks_eq (n r i : ℕ) : blocks n r i = total n r (128*i) := by
  induction i with
  | zero => simp [blocks,total]
  | succ i ih => rw [blocks, ih, segment_eq, Nat.mul_succ]

def evaluate (n r : ℕ) := blocks n r (r / 128) + segment n r (128*(r / 128)) (r % 128)

theorem evaluate_eq (n r : ℕ) : evaluate n r = total n r r := by
  rw [evaluate, blocks_eq, segment_eq, Nat.div_add_mod]

theorem witness (m n : ℕ) (hn : 0 < n) (h : evaluate n n.sqrt = m) :
    ∃ x : ℕ, 1 ≤ x ∧ z x = m := by
  have hset : (Icc 1 n.sqrt).filter (fun b => 2 ≤ b) = Icc 2 n.sqrt := by
    ext b
    simp only [mem_filter, mem_Icc]
    omega
  refine ⟨n, hn, ?_⟩
  rw [count_formula _ hn, ← h, evaluate_eq, total_eq, sum_add_distrib,
      ← sum_filter (fun b : ℕ => 2 ≤ b), hset, ← sum_filter (fun b => b ∣ n ∧ n.sqrt < n / b)]
  simp

end ZeroCounts

open ZeroCounts OMA.S_oeis_a111364

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part0 (m : ℕ) (ha : 0 ≤ m) (hb : m ≤ 19) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 0 1 (by decide) (by decide +kernel)
  · exact witness 1 2 (by decide) (by decide +kernel)
  · exact witness 2 5 (by decide) (by decide +kernel)
  · exact witness 3 4 (by decide) (by decide +kernel)
  · exact witness 4 22 (by decide) (by decide +kernel)
  · exact witness 5 8 (by decide) (by decide +kernel)
  · exact witness 6 12 (by decide) (by decide +kernel)
  · exact witness 7 27 (by decide) (by decide +kernel)
  · exact witness 8 16 (by decide) (by decide +kernel)
  · exact witness 9 18 (by decide) (by decide +kernel)
  · exact witness 10 50 (by decide) (by decide +kernel)
  · exact witness 11 32 (by decide) (by decide +kernel)
  · exact witness 12 54 (by decide) (by decide +kernel)
  · exact witness 13 36 (by decide) (by decide +kernel)
  · exact witness 14 66 (by decide) (by decide +kernel)
  · exact witness 15 64 (by decide) (by decide +kernel)
  · exact witness 16 100 (by decide) (by decide +kernel)
  · exact witness 17 84 (by decide) (by decide +kernel)
  · exact witness 18 72 (by decide) (by decide +kernel)
  · exact witness 19 132 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part20 (m : ℕ) (ha : 20 ≤ m) (hb : m ≤ 39) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 20 128 (by decide) (by decide +kernel)
  · exact witness 21 200 (by decide) (by decide +kernel)
  · exact witness 22 168 (by decide) (by decide +kernel)
  · exact witness 23 280 (by decide) (by decide +kernel)
  · exact witness 24 144 (by decide) (by decide +kernel)
  · exact witness 25 252 (by decide) (by decide +kernel)
  · exact witness 26 270 (by decide) (by decide +kernel)
  · exact witness 27 264 (by decide) (by decide +kernel)
  · exact witness 28 300 (by decide) (by decide +kernel)
  · exact witness 29 288 (by decide) (by decide +kernel)
  · exact witness 30 360 (by decide) (by decide +kernel)
  · exact witness 31 528 (by decide) (by decide +kernel)
  · exact witness 32 600 (by decide) (by decide +kernel)
  · exact witness 33 504 (by decide) (by decide +kernel)
  · exact witness 34 780 (by decide) (by decide +kernel)
  · exact witness 35 1040 (by decide) (by decide +kernel)
  · exact witness 36 540 (by decide) (by decide +kernel)
  · exact witness 37 1026 (by decide) (by decide +kernel)
  · exact witness 38 1092 (by decide) (by decide +kernel)
  · exact witness 39 840 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part40 (m : ℕ) (ha : 40 ≤ m) (hb : m ≤ 59) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 40 720 (by decide) (by decide +kernel)
  · exact witness 41 1152 (by decide) (by decide +kernel)
  · exact witness 42 900 (by decide) (by decide +kernel)
  · exact witness 43 1320 (by decide) (by decide +kernel)
  · exact witness 44 1296 (by decide) (by decide +kernel)
  · exact witness 45 2184 (by decide) (by decide +kernel)
  · exact witness 46 1260 (by decide) (by decide +kernel)
  · exact witness 47 1080 (by decide) (by decide +kernel)
  · exact witness 48 1680 (by decide) (by decide +kernel)
  · exact witness 49 2376 (by decide) (by decide +kernel)
  · exact witness 50 2340 (by decide) (by decide +kernel)
  · exact witness 51 3150 (by decide) (by decide +kernel)
  · exact witness 52 2304 (by decide) (by decide +kernel)
  · exact witness 53 1800 (by decide) (by decide +kernel)
  · exact witness 54 3960 (by decide) (by decide +kernel)
  · exact witness 55 2700 (by decide) (by decide +kernel)
  · exact witness 56 2160 (by decide) (by decide +kernel)
  · exact witness 57 3360 (by decide) (by decide +kernel)
  · exact witness 58 4104 (by decide) (by decide +kernel)
  · exact witness 59 2880 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part60 (m : ℕ) (ha : 60 ≤ m) (hb : m ≤ 79) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 60 4800 (by decide) (by decide +kernel)
  · exact witness 61 2520 (by decide) (by decide +kernel)
  · exact witness 62 4200 (by decide) (by decide +kernel)
  · exact witness 63 7020 (by decide) (by decide +kernel)
  · exact witness 64 3600 (by decide) (by decide +kernel)
  · exact witness 65 10944 (by decide) (by decide +kernel)
  · exact witness 66 4320 (by decide) (by decide +kernel)
  · exact witness 67 4620 (by decide) (by decide +kernel)
  · exact witness 68 6930 (by decide) (by decide +kernel)
  · exact witness 69 6480 (by decide) (by decide +kernel)
  · exact witness 70 8208 (by decide) (by decide +kernel)
  · exact witness 71 7920 (by decide) (by decide +kernel)
  · exact witness 72 6300 (by decide) (by decide +kernel)
  · exact witness 73 10920 (by decide) (by decide +kernel)
  · exact witness 74 6720 (by decide) (by decide +kernel)
  · exact witness 75 12096 (by decide) (by decide +kernel)
  · exact witness 76 12480 (by decide) (by decide +kernel)
  · exact witness 77 5040 (by decide) (by decide +kernel)
  · exact witness 78 7200 (by decide) (by decide +kernel)
  · exact witness 79 11880 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part80 (m : ℕ) (ha : 80 ≤ m) (hb : m ≤ 99) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 80 8400 (by decide) (by decide +kernel)
  · exact witness 81 12960 (by decide) (by decide +kernel)
  · exact witness 82 16560 (by decide) (by decide +kernel)
  · exact witness 83 10800 (by decide) (by decide +kernel)
  · exact witness 84 9240 (by decide) (by decide +kernel)
  · exact witness 85 16632 (by decide) (by decide +kernel)
  · exact witness 86 21000 (by decide) (by decide +kernel)
  · exact witness 87 10080 (by decide) (by decide +kernel)
  · exact witness 88 40950 (by decide) (by decide +kernel)
  · exact witness 89 17280 (by decide) (by decide +kernel)
  · exact witness 90 18000 (by decide) (by decide +kernel)
  · exact witness 91 20520 (by decide) (by decide +kernel)
  · exact witness 92 14400 (by decide) (by decide +kernel)
  · exact witness 93 12600 (by decide) (by decide +kernel)
  · exact witness 94 16800 (by decide) (by decide +kernel)
  · exact witness 95 31500 (by decide) (by decide +kernel)
  · exact witness 96 13860 (by decide) (by decide +kernel)
  · exact witness 97 21600 (by decide) (by decide +kernel)
  · exact witness 98 15120 (by decide) (by decide +kernel)
  · exact witness 99 33120 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part100 (m : ℕ) (ha : 100 ≤ m) (hb : m ≤ 119) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 100 18480 (by decide) (by decide +kernel)
  · exact witness 101 23760 (by decide) (by decide +kernel)
  · exact witness 102 39312 (by decide) (by decide +kernel)
  · exact witness 103 34560 (by decide) (by decide +kernel)
  · exact witness 104 28800 (by decide) (by decide +kernel)
  · exact witness 105 20160 (by decide) (by decide +kernel)
  · exact witness 106 44352 (by decide) (by decide +kernel)
  · exact witness 107 34320 (by decide) (by decide +kernel)
  · exact witness 108 66600 (by decide) (by decide +kernel)
  · exact witness 109 43680 (by decide) (by decide +kernel)
  · exact witness 110 37440 (by decide) (by decide +kernel)
  · exact witness 111 33600 (by decide) (by decide +kernel)
  · exact witness 112 46200 (by decide) (by decide +kernel)
  · exact witness 113 25200 (by decide) (by decide +kernel)
  · exact witness 114 51480 (by decide) (by decide +kernel)
  · exact witness 115 37800 (by decide) (by decide +kernel)
  · exact witness 116 30240 (by decide) (by decide +kernel)
  · exact witness 117 43200 (by decide) (by decide +kernel)
  · exact witness 118 36960 (by decide) (by decide +kernel)
  · exact witness 119 39600 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part120 (m : ℕ) (ha : 120 ≤ m) (hb : m ≤ 139) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 120 40320 (by decide) (by decide +kernel)
  · exact witness 121 27720 (by decide) (by decide +kernel)
  · exact witness 122 63000 (by decide) (by decide +kernel)
  · exact witness 123 57600 (by decide) (by decide +kernel)
  · exact witness 124 67200 (by decide) (by decide +kernel)
  · exact witness 125 45360 (by decide) (by decide +kernel)
  · exact witness 126 82080 (by decide) (by decide +kernel)
  · exact witness 127 103680 (by decide) (by decide +kernel)
  · exact witness 128 78624 (by decide) (by decide +kernel)
  · exact witness 129 87360 (by decide) (by decide +kernel)
  · exact witness 130 114240 (by decide) (by decide +kernel)
  · exact witness 131 79380 (by decide) (by decide +kernel)
  · exact witness 132 59400 (by decide) (by decide +kernel)
  · exact witness 133 65520 (by decide) (by decide +kernel)
  · exact witness 134 50400 (by decide) (by decide +kernel)
  · exact witness 135 86400 (by decide) (by decide +kernel)
  · exact witness 136 152460 (by decide) (by decide +kernel)
  · exact witness 137 70560 (by decide) (by decide +kernel)
  · exact witness 138 73920 (by decide) (by decide +kernel)
  · exact witness 139 60480 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part140 (m : ℕ) (ha : 140 ≤ m) (hb : m ≤ 159) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 140 69300 (by decide) (by decide +kernel)
  · exact witness 141 79200 (by decide) (by decide +kernel)
  · exact witness 142 113400 (by decide) (by decide +kernel)
  · exact witness 143 88200 (by decide) (by decide +kernel)
  · exact witness 144 55440 (by decide) (by decide +kernel)
  · exact witness 145 115920 (by decide) (by decide +kernel)
  · exact witness 146 75600 (by decide) (by decide +kernel)
  · exact witness 147 90720 (by decide) (by decide +kernel)
  · exact witness 148 129600 (by decide) (by decide +kernel)
  · exact witness 149 105840 (by decide) (by decide +kernel)
  · exact witness 150 120120 (by decide) (by decide +kernel)
  · exact witness 151 126000 (by decide) (by decide +kernel)
  · exact witness 152 147840 (by decide) (by decide +kernel)
  · exact witness 153 234000 (by decide) (by decide +kernel)
  · exact witness 154 83160 (by decide) (by decide +kernel)
  · exact witness 155 120960 (by decide) (by decide +kernel)
  · exact witness 156 229680 (by decide) (by decide +kernel)
  · exact witness 157 238680 (by decide) (by decide +kernel)
  · exact witness 158 131040 (by decide) (by decide +kernel)
  · exact witness 159 178200 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part160 (m : ℕ) (ha : 160 ≤ m) (hb : m ≤ 179) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 160 158400 (by decide) (by decide +kernel)
  · exact witness 161 100800 (by decide) (by decide +kernel)
  · exact witness 162 158760 (by decide) (by decide +kernel)
  · exact witness 163 214200 (by decide) (by decide +kernel)
  · exact witness 164 141120 (by decide) (by decide +kernel)
  · exact witness 165 118800 (by decide) (by decide +kernel)
  · exact witness 166 245700 (by decide) (by decide +kernel)
  · exact witness 167 218400 (by decide) (by decide +kernel)
  · exact witness 168 171360 (by decide) (by decide +kernel)
  · exact witness 169 235620 (by decide) (by decide +kernel)
  · exact witness 170 205920 (by decide) (by decide +kernel)
  · exact witness 171 239400 (by decide) (by decide +kernel)
  · exact witness 172 110880 (by decide) (by decide +kernel)
  · exact witness 173 211680 (by decide) (by decide +kernel)
  · exact witness 174 176400 (by decide) (by decide +kernel)
  · exact witness 175 181440 (by decide) (by decide +kernel)
  · exact witness 176 252000 (by decide) (by decide +kernel)
  · exact witness 177 207900 (by decide) (by decide +kernel)
  · exact witness 178 314160 (by decide) (by decide +kernel)
  · exact witness 179 196560 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part180 (m : ℕ) (ha : 180 ≤ m) (hb : m ≤ 199) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 180 201600 (by decide) (by decide +kernel)
  · exact witness 181 371280 (by decide) (by decide +kernel)
  · exact witness 182 226800 (by decide) (by decide +kernel)
  · exact witness 183 396000 (by decide) (by decide +kernel)
  · exact witness 184 262080 (by decide) (by decide +kernel)
  · exact witness 185 240240 (by decide) (by decide +kernel)
  · exact witness 186 166320 (by decide) (by decide +kernel)
  · exact witness 187 425040 (by decide) (by decide +kernel)
  · exact witness 188 237600 (by decide) (by decide +kernel)
  · exact witness 189 347760 (by decide) (by decide +kernel)
  · exact witness 190 257040 (by decide) (by decide +kernel)
  · exact witness 191 369600 (by decide) (by decide +kernel)
  · exact witness 192 249480 (by decide) (by decide +kernel)
  · exact witness 193 342720 (by decide) (by decide +kernel)
  · exact witness 194 559440 (by decide) (by decide +kernel)
  · exact witness 195 221760 (by decide) (by decide +kernel)
  · exact witness 196 378000 (by decide) (by decide +kernel)
  · exact witness 197 550800 (by decide) (by decide +kernel)
  · exact witness 198 483840 (by decide) (by decide +kernel)
  · exact witness 199 317520 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part200 (m : ℕ) (ha : 200 ≤ m) (hb : m ≤ 219) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 200 356400 (by decide) (by decide +kernel)
  · exact witness 201 538560 (by decide) (by decide +kernel)
  · exact witness 202 352800 (by decide) (by decide +kernel)
  · exact witness 203 633600 (by decide) (by decide +kernel)
  · exact witness 204 753984 (by decide) (by decide +kernel)
  · exact witness 205 302400 (by decide) (by decide +kernel)
  · exact witness 206 327600 (by decide) (by decide +kernel)
  · exact witness 207 458640 (by decide) (by decide +kernel)
  · exact witness 208 622440 (by decide) (by decide +kernel)
  · exact witness 209 403200 (by decide) (by decide +kernel)
  · exact witness 210 730800 (by decide) (by decide +kernel)
  · exact witness 211 478800 (by decide) (by decide +kernel)
  · exact witness 212 561600 (by decide) (by decide +kernel)
  · exact witness 213 491400 (by decide) (by decide +kernel)
  · exact witness 214 277200 (by decide) (by decide +kernel)
  · exact witness 215 360360 (by decide) (by decide +kernel)
  · exact witness 216 687960 (by decide) (by decide +kernel)
  · exact witness 217 393120 (by decide) (by decide +kernel)
  · exact witness 218 579600 (by decide) (by decide +kernel)
  · exact witness 219 453600 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part220 (m : ℕ) (ha : 220 ≤ m) (hb : m ≤ 239) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 220 471240 (by decide) (by decide +kernel)
  · exact witness 221 443520 (by decide) (by decide +kernel)
  · exact witness 222 332640 (by decide) (by decide +kernel)
  · exact witness 223 772200 (by decide) (by decide +kernel)
  · exact witness 224 415800 (by decide) (by decide +kernel)
  · exact witness 225 927360 (by decide) (by decide +kernel)
  · exact witness 226 952560 (by decide) (by decide +kernel)
  · exact witness 227 529200 (by decide) (by decide +kernel)
  · exact witness 228 823680 (by decide) (by decide +kernel)
  · exact witness 229 589680 (by decide) (by decide +kernel)
  · exact witness 230 498960 (by decide) (by decide +kernel)
  · exact witness 231 1071000 (by decide) (by decide +kernel)
  · exact witness 232 604800 (by decide) (by decide +kernel)
  · exact witness 233 793800 (by decide) (by decide +kernel)
  · exact witness 234 756000 (by decide) (by decide +kernel)
  · exact witness 235 926640 (by decide) (by decide +kernel)
  · exact witness 236 846720 (by decide) (by decide +kernel)
  · exact witness 237 790020 (by decide) (by decide +kernel)
  · exact witness 238 1392300 (by decide) (by decide +kernel)
  · exact witness 239 1088640 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part240 (m : ℕ) (ha : 240 ≤ m) (hb : m ≤ 259) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 240 1188000 (by decide) (by decide +kernel)
  · exact witness 241 1640520 (by decide) (by decide +kernel)
  · exact witness 242 655200 (by decide) (by decide +kernel)
  · exact witness 243 900900 (by decide) (by decide +kernel)
  · exact witness 244 970200 (by decide) (by decide +kernel)
  · exact witness 245 1069200 (by decide) (by decide +kernel)
  · exact witness 246 856800 (by decide) (by decide +kernel)
  · exact witness 247 705600 (by decide) (by decide +kernel)
  · exact witness 248 1134000 (by decide) (by decide +kernel)
  · exact witness 249 1346400 (by decide) (by decide +kernel)
  · exact witness 250 554400 (by decide) (by decide +kernel)
  · exact witness 251 786240 (by decide) (by decide +kernel)
  · exact witness 252 1178100 (by decide) (by decide +kernel)
  · exact witness 253 1591200 (by decide) (by decide +kernel)
  · exact witness 254 887040 (by decide) (by decide +kernel)
  · exact witness 255 665280 (by decide) (by decide +kernel)
  · exact witness 256 1499400 (by decide) (by decide +kernel)
  · exact witness 257 1949220 (by decide) (by decide +kernel)
  · exact witness 258 1149120 (by decide) (by decide +kernel)
  · exact witness 259 1391040 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part260 (m : ℕ) (ha : 260 ≤ m) (hb : m ≤ 279) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 260 907200 (by decide) (by decide +kernel)
  · exact witness 261 1028160 (by decide) (by decide +kernel)
  · exact witness 262 1764000 (by decide) (by decide +kernel)
  · exact witness 263 720720 (by decide) (by decide +kernel)
  · exact witness 264 942480 (by decide) (by decide +kernel)
  · exact witness 265 1270080 (by decide) (by decide +kernel)
  · exact witness 266 1058400 (by decide) (by decide +kernel)
  · exact witness 267 1285200 (by decide) (by decide +kernel)
  · exact witness 268 1113840 (by decide) (by decide +kernel)
  · exact witness 269 1621620 (by decide) (by decide +kernel)
  · exact witness 270 1179360 (by decide) (by decide +kernel)
  · exact witness 271 997920 (by decide) (by decide +kernel)
  · exact witness 272 1053360 (by decide) (by decide +kernel)
  · exact witness 273 1375920 (by decide) (by decide +kernel)
  · exact witness 274 1164240 (by decide) (by decide +kernel)
  · exact witness 275 1829520 (by decide) (by decide +kernel)
  · exact witness 276 1201200 (by decide) (by decide +kernel)
  · exact witness 277 1411200 (by decide) (by decide +kernel)
  · exact witness 278 1542240 (by decide) (by decide +kernel)
  · exact witness 279 1496880 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part280 (m : ℕ) (ha : 280 ≤ m) (hb : m ≤ 299) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 280 1607760 (by decide) (by decide +kernel)
  · exact witness 281 1413720 (by decide) (by decide +kernel)
  · exact witness 282 1552320 (by decide) (by decide +kernel)
  · exact witness 283 831600 (by decide) (by decide +kernel)
  · exact witness 284 2059200 (by decide) (by decide +kernel)
  · exact witness 285 1247400 (by decide) (by decide +kernel)
  · exact witness 286 2260440 (by decide) (by decide +kernel)
  · exact witness 287 1081080 (by decide) (by decide +kernel)
  · exact witness 288 2587200 (by decide) (by decide +kernel)
  · exact witness 289 1867320 (by decide) (by decide +kernel)
  · exact witness 290 3057600 (by decide) (by decide +kernel)
  · exact witness 291 1330560 (by decide) (by decide +kernel)
  · exact witness 292 2625480 (by decide) (by decide +kernel)
  · exact witness 293 1915200 (by decide) (by decide +kernel)
  · exact witness 294 1713600 (by decide) (by decide +kernel)
  · exact witness 295 1580040 (by decide) (by decide +kernel)
  · exact witness 296 1108800 (by decide) (by decide +kernel)
  · exact witness 297 2540160 (by decide) (by decide +kernel)
  · exact witness 298 3182400 (by decide) (by decide +kernel)
  · exact witness 299 2056320 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part300 (m : ℕ) (ha : 300 ≤ m) (hb : m ≤ 319) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 300 5512320 (by decide) (by decide +kernel)
  · exact witness 301 3556800 (by decide) (by decide +kernel)
  · exact witness 302 2318400 (by decide) (by decide +kernel)
  · exact witness 303 3024000 (by decide) (by decide +kernel)
  · exact witness 304 4082400 (by decide) (by decide +kernel)
  · exact witness 305 4268160 (by decide) (by decide +kernel)
  · exact witness 306 6988800 (by decide) (by decide +kernel)
  · exact witness 307 5342400 (by decide) (by decide +kernel)
  · exact witness 308 1441440 (by decide) (by decide +kernel)
  · exact witness 309 5040000 (by decide) (by decide +kernel)
  · exact witness 310 1940400 (by decide) (by decide +kernel)
  · exact witness 311 2227680 (by decide) (by decide +kernel)
  · exact witness 312 2721600 (by decide) (by decide +kernel)
  · exact witness 313 1801800 (by decide) (by decide +kernel)
  · exact witness 314 2550240 (by decide) (by decide +kernel)
  · exact witness 315 2358720 (by decide) (by decide +kernel)
  · exact witness 316 2116800 (by decide) (by decide +kernel)
  · exact witness 317 2293200 (by decide) (by decide +kernel)
  · exact witness 318 1995840 (by decide) (by decide +kernel)
  · exact witness 319 3298680 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part320 (m : ℕ) (ha : 320 ≤ m) (hb : m ≤ 339) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 320 2570400 (by decide) (by decide +kernel)
  · exact witness 321 2356200 (by decide) (by decide +kernel)
  · exact witness 322 1884960 (by decide) (by decide +kernel)
  · exact witness 323 2620800 (by decide) (by decide +kernel)
  · exact witness 324 1965600 (by decide) (by decide +kernel)
  · exact witness 325 3112200 (by decide) (by decide +kernel)
  · exact witness 326 2772000 (by decide) (by decide +kernel)
  · exact witness 327 1663200 (by decide) (by decide +kernel)
  · exact witness 328 2217600 (by decide) (by decide +kernel)
  · exact witness 329 3950100 (by decide) (by decide +kernel)
  · exact witness 330 2328480 (by decide) (by decide +kernel)
  · exact witness 331 2661120 (by decide) (by decide +kernel)
  · exact witness 332 4021920 (by decide) (by decide +kernel)
  · exact witness 333 2106720 (by decide) (by decide +kernel)
  · exact witness 334 4948020 (by decide) (by decide +kernel)
  · exact witness 335 3175200 (by decide) (by decide +kernel)
  · exact witness 336 4536000 (by decide) (by decide +kernel)
  · exact witness 337 2948400 (by decide) (by decide +kernel)
  · exact witness 338 4868640 (by decide) (by decide +kernel)
  · exact witness 339 4915680 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part340 (m : ℕ) (ha : 340 ≤ m) (hb : m ≤ 359) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 340 4084080 (by decide) (by decide +kernel)
  · exact witness 341 4762800 (by decide) (by decide +kernel)
  · exact witness 342 4204200 (by decide) (by decide +kernel)
  · exact witness 343 3492720 (by decide) (by decide +kernel)
  · exact witness 344 5397840 (by decide) (by decide +kernel)
  · exact witness 345 3825360 (by decide) (by decide +kernel)
  · exact witness 346 4851000 (by decide) (by decide +kernel)
  · exact witness 347 5216400 (by decide) (by decide +kernel)
  · exact witness 348 3341520 (by decide) (by decide +kernel)
  · exact witness 349 2162160 (by decide) (by decide +kernel)
  · exact witness 350 2827440 (by decide) (by decide +kernel)
  · exact witness 351 2494800 (by decide) (by decide +kernel)
  · exact witness 352 6058800 (by decide) (by decide +kernel)
  · exact witness 353 5738040 (by decide) (by decide +kernel)
  · exact witness 354 3243240 (by decide) (by decide +kernel)
  · exact witness 355 4520880 (by decide) (by decide +kernel)
  · exact witness 356 4823280 (by decide) (by decide +kernel)
  · exact witness 357 5250960 (by decide) (by decide +kernel)
  · exact witness 358 3734640 (by decide) (by decide +kernel)
  · exact witness 359 5012280 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part360 (m : ℕ) (ha : 360 ≤ m) (hb : m ≤ 379) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 360 4158000 (by decide) (by decide +kernel)
  · exact witness 361 6894720 (by decide) (by decide +kernel)
  · exact witness 362 4740120 (by decide) (by decide +kernel)
  · exact witness 363 2882880 (by decide) (by decide +kernel)
  · exact witness 364 6168960 (by decide) (by decide +kernel)
  · exact witness 365 6426000 (by decide) (by decide +kernel)
  · exact witness 366 3880800 (by decide) (by decide +kernel)
  · exact witness 367 4883760 (by decide) (by decide +kernel)
  · exact witness 368 4586400 (by decide) (by decide +kernel)
  · exact witness 369 3931200 (by decide) (by decide +kernel)
  · exact witness 370 3769920 (by decide) (by decide +kernel)
  · exact witness 371 5100480 (by decide) (by decide +kernel)
  · exact witness 372 4435200 (by decide) (by decide +kernel)
  · exact witness 373 6552000 (by decide) (by decide +kernel)
  · exact witness 374 5322240 (by decide) (by decide +kernel)
  · exact witness 375 6098400 (by decide) (by decide +kernel)
  · exact witness 376 5745600 (by decide) (by decide +kernel)
  · exact witness 377 4804800 (by decide) (by decide +kernel)
  · exact witness 378 6431040 (by decide) (by decide +kernel)
  · exact witness 379 7425600 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part380 (m : ℕ) (ha : 380 ≤ m) (hb : m ≤ 399) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 380 4213440 (by decide) (by decide +kernel)
  · exact witness 381 8769600 (by decide) (by decide +kernel)
  · exact witness 382 5987520 (by decide) (by decide +kernel)
  · exact witness 383 3326400 (by decide) (by decide +kernel)
  · exact witness 384 6703200 (by decide) (by decide +kernel)
  · exact witness 385 4656960 (by decide) (by decide +kernel)
  · exact witness 386 8043840 (by decide) (by decide +kernel)
  · exact witness 387 8078400 (by decide) (by decide +kernel)
  · exact witness 388 8981280 (by decide) (by decide +kernel)
  · exact witness 389 8568000 (by decide) (by decide +kernel)
  · exact witness 390 5140800 (by decide) (by decide +kernel)
  · exact witness 391 10886400 (by decide) (by decide +kernel)
  · exact witness 392 9525600 (by decide) (by decide +kernel)
  · exact witness 393 5569200 (by decide) (by decide +kernel)
  · exact witness 394 3603600 (by decide) (by decide +kernel)
  · exact witness 395 4712400 (by decide) (by decide +kernel)
  · exact witness 396 6597360 (by decide) (by decide +kernel)
  · exact witness 397 10670400 (by decide) (by decide +kernel)
  · exact witness 398 6350400 (by decide) (by decide +kernel)
  · exact witness 399 8751600 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part400 (m : ℕ) (ha : 400 ≤ m) (hb : m ≤ 419) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 400 6224400 (by decide) (by decide +kernel)
  · exact witness 401 6375600 (by decide) (by decide +kernel)
  · exact witness 402 5896800 (by decide) (by decide +kernel)
  · exact witness 403 7534800 (by decide) (by decide +kernel)
  · exact witness 404 8255520 (by decide) (by decide +kernel)
  · exact witness 405 5045040 (by decide) (by decide +kernel)
  · exact witness 406 5266800 (by decide) (by decide +kernel)
  · exact witness 407 8168160 (by decide) (by decide +kernel)
  · exact witness 408 8953560 (by decide) (by decide +kernel)
  · exact witness 409 5821200 (by decide) (by decide +kernel)
  · exact witness 410 8408400 (by decide) (by decide +kernel)
  · exact witness 411 5405400 (by decide) (by decide +kernel)
  · exact witness 412 7650720 (by decide) (by decide +kernel)
  · exact witness 413 6683040 (by decide) (by decide +kernel)
  · exact witness 414 4989600 (by decide) (by decide +kernel)
  · exact witness 415 6126120 (by decide) (by decide +kernel)
  · exact witness 416 9129120 (by decide) (by decide +kernel)
  · exact witness 417 5654880 (by decide) (by decide +kernel)
  · exact witness 418 4324320 (by decide) (by decide +kernel)
  · exact witness 419 12307680 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part420 (m : ℕ) (ha : 420 ≤ m) (hb : m ≤ 439) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 420 7469280 (by decide) (by decide +kernel)
  · exact witness 421 5765760 (by decide) (by decide +kernel)
  · exact witness 422 8316000 (by decide) (by decide +kernel)
  · exact witness 423 12065760 (by decide) (by decide +kernel)
  · exact witness 424 9041760 (by decide) (by decide +kernel)
  · exact witness 425 9009000 (by decide) (by decide +kernel)
  · exact witness 426 7539840 (by decide) (by decide +kernel)
  · exact witness 427 8353800 (by decide) (by decide +kernel)
  · exact witness 428 9828000 (by decide) (by decide +kernel)
  · exact witness 429 7761600 (by decide) (by decide +kernel)
  · exact witness 430 7900200 (by decide) (by decide +kernel)
  · exact witness 431 11975040 (by decide) (by decide +kernel)
  · exact witness 432 6652800 (by decide) (by decide +kernel)
  · exact witness 433 14364000 (by decide) (by decide +kernel)
  · exact witness 434 12355200 (by decide) (by decide +kernel)
  · exact witness 435 6320160 (by decide) (by decide +kernel)
  · exact witness 436 10281600 (by decide) (by decide +kernel)
  · exact witness 437 8482320 (by decide) (by decide +kernel)
  · exact witness 438 9172800 (by decide) (by decide +kernel)
  · exact witness 439 9767520 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part440 (m : ℕ) (ha : 440 ≤ m) (hb : m ≤ 459) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 440 11203920 (by decide) (by decide +kernel)
  · exact witness 441 19474560 (by decide) (by decide +kernel)
  · exact witness 442 6486480 (by decide) (by decide +kernel)
  · exact witness 443 19152000 (by decide) (by decide +kernel)
  · exact witness 444 11995200 (by decide) (by decide +kernel)
  · exact witness 445 10024560 (by decide) (by decide +kernel)
  · exact witness 446 12474000 (by decide) (by decide +kernel)
  · exact witness 447 17035200 (by decide) (by decide +kernel)
  · exact witness 448 13406400 (by decide) (by decide +kernel)
  · exact witness 449 34791120 (by decide) (by decide +kernel)
  · exact witness 450 30643200 (by decide) (by decide +kernel)
  · exact witness 451 17735760 (by decide) (by decide +kernel)
  · exact witness 452 23904720 (by decide) (by decide +kernel)
  · exact witness 453 20790000 (by decide) (by decide +kernel)
  · exact witness 454 17075520 (by decide) (by decide +kernel)
  · exact witness 455 35280000 (by decide) (by decide +kernel)
  · exact witness 456 17100720 (by decide) (by decide +kernel)
  · exact witness 457 27927900 (by decide) (by decide +kernel)
  · exact witness 458 17740800 (by decide) (by decide +kernel)
  · exact witness 459 30294000 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part460 (m : ℕ) (ha : 460 ≤ m) (hb : m ≤ 479) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 460 14742000 (by decide) (by decide +kernel)
  · exact witness 461 23166000 (by decide) (by decide +kernel)
  · exact witness 462 7207200 (by decide) (by decide +kernel)
  · exact witness 463 31337460 (by decide) (by decide +kernel)
  · exact witness 464 42094080 (by decide) (by decide +kernel)
  · exact witness 465 25132800 (by decide) (by decide +kernel)
  · exact witness 466 9424800 (by decide) (by decide +kernel)
  · exact witness 467 22383900 (by decide) (by decide +kernel)
  · exact witness 468 11138400 (by decide) (by decide +kernel)
  · exact witness 469 19051200 (by decide) (by decide +kernel)
  · exact witness 470 16493400 (by decide) (by decide +kernel)
  · exact witness 471 12751200 (by decide) (by decide +kernel)
  · exact witness 472 19819800 (by decide) (by decide +kernel)
  · exact witness 473 10090080 (by decide) (by decide +kernel)
  · exact witness 474 10533600 (by decide) (by decide +kernel)
  · exact witness 475 15069600 (by decide) (by decide +kernel)
  · exact witness 476 15855840 (by decide) (by decide +kernel)
  · exact witness 477 15079680 (by decide) (by decide +kernel)
  · exact witness 478 24324300 (by decide) (by decide +kernel)
  · exact witness 479 19492200 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part480 (m : ℕ) (ha : 480 ≤ m) (hb : m ≤ 499) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 480 17503200 (by decide) (by decide +kernel)
  · exact witness 481 13759200 (by decide) (by decide +kernel)
  · exact witness 482 8648640 (by decide) (by decide +kernel)
  · exact witness 483 12612600 (by decide) (by decide +kernel)
  · exact witness 484 9979200 (by decide) (by decide +kernel)
  · exact witness 485 17690400 (by decide) (by decide +kernel)
  · exact witness 486 14747040 (by decide) (by decide +kernel)
  · exact witness 487 13305600 (by decide) (by decide +kernel)
  · exact witness 488 11642400 (by decide) (by decide +kernel)
  · exact witness 489 20563200 (by decide) (by decide +kernel)
  · exact witness 490 27820800 (by decide) (by decide +kernel)
  · exact witness 491 17992800 (by decide) (by decide +kernel)
  · exact witness 492 19404000 (by decide) (by decide +kernel)
  · exact witness 493 11309760 (by decide) (by decide +kernel)
  · exact witness 494 17236800 (by decide) (by decide +kernel)
  · exact witness 495 22800960 (by decide) (by decide +kernel)
  · exact witness 496 12640320 (by decide) (by decide +kernel)
  · exact witness 497 21003840 (by decide) (by decide +kernel)
  · exact witness 498 19656000 (by decide) (by decide +kernel)
  · exact witness 499 20109600 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part500 (m : ℕ) (ha : 500 ≤ m) (hb : m ≤ 519) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 500 24393600 (by decide) (by decide +kernel)
  · exact witness 501 23990400 (by decide) (by decide +kernel)
  · exact witness 502 35078400 (by decide) (by decide +kernel)
  · exact witness 503 26812800 (by decide) (by decide +kernel)
  · exact witness 504 19535040 (by decide) (by decide +kernel)
  · exact witness 505 28728000 (by decide) (by decide +kernel)
  · exact witness 506 30888000 (by decide) (by decide +kernel)
  · exact witness 507 25704000 (by decide) (by decide +kernel)
  · exact witness 508 45144000 (by decide) (by decide +kernel)
  · exact witness 509 25401600 (by decide) (by decide +kernel)
  · exact witness 510 26666640 (by decide) (by decide +kernel)
  · exact witness 511 31933440 (by decide) (by decide +kernel)
  · exact witness 512 17907120 (by decide) (by decide +kernel)
  · exact witness 513 24227280 (by decide) (by decide +kernel)
  · exact witness 514 12252240 (by decide) (by decide +kernel)
  · exact witness 515 16576560 (by decide) (by decide +kernel)
  · exact witness 516 12972960 (by decide) (by decide +kernel)
  · exact witness 517 10810800 (by decide) (by decide +kernel)
  · exact witness 518 14137200 (by decide) (by decide +kernel)
  · exact witness 519 21162960 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part520 (m : ℕ) (ha : 520 ≤ m) (hb : m ≤ 539) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 520 17463600 (by decide) (by decide +kernel)
  · exact witness 521 22604400 (by decide) (by decide +kernel)
  · exact witness 522 22702680 (by decide) (by decide +kernel)
  · exact witness 523 19459440 (by decide) (by decide +kernel)
  · exact witness 524 16216200 (by decide) (by decide +kernel)
  · exact witness 525 23700600 (by decide) (by decide +kernel)
  · exact witness 526 20049120 (by decide) (by decide +kernel)
  · exact witness 527 35212320 (by decide) (by decide +kernel)
  · exact witness 528 16964640 (by decide) (by decide +kernel)
  · exact witness 529 15800400 (by decide) (by decide +kernel)
  · exact witness 530 18018000 (by decide) (by decide +kernel)
  · exact witness 531 18673200 (by decide) (by decide +kernel)
  · exact witness 532 23587200 (by decide) (by decide +kernel)
  · exact witness 533 23390640 (by decide) (by decide +kernel)
  · exact witness 534 19792080 (by decide) (by decide +kernel)
  · exact witness 535 21205800 (by decide) (by decide +kernel)
  · exact witness 536 30844800 (by decide) (by decide +kernel)
  · exact witness 537 26611200 (by decide) (by decide +kernel)
  · exact witness 538 33022080 (by decide) (by decide +kernel)
  · exact witness 539 32672640 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part540 (m : ℕ) (ha : 540 ≤ m) (hb : m ≤ 559) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 540 41731200 (by decide) (by decide +kernel)
  · exact witness 541 33707520 (by decide) (by decide +kernel)
  · exact witness 542 38427480 (by decide) (by decide +kernel)
  · exact witness 543 19958400 (by decide) (by decide +kernel)
  · exact witness 544 45821160 (by decide) (by decide +kernel)
  · exact witness 545 14414400 (by decide) (by decide +kernel)
  · exact witness 546 43182720 (by decide) (by decide +kernel)
  · exact witness 547 26732160 (by decide) (by decide +kernel)
  · exact witness 548 22276800 (by decide) (by decide +kernel)
  · exact witness 549 24864840 (by decide) (by decide +kernel)
  · exact witness 550 31046400 (by decide) (by decide +kernel)
  · exact witness 551 17297280 (by decide) (by decide +kernel)
  · exact witness 552 20540520 (by decide) (by decide +kernel)
  · exact witness 553 21067200 (by decide) (by decide +kernel)
  · exact witness 554 24897600 (by decide) (by decide +kernel)
  · exact witness 555 25502400 (by decide) (by decide +kernel)
  · exact witness 556 30139200 (by decide) (by decide +kernel)
  · exact witness 557 35343000 (by decide) (by decide +kernel)
  · exact witness 558 29494080 (by decide) (by decide +kernel)
  · exact witness 559 29877120 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part560 (m : ℕ) (ha : 560 ≤ m) (hb : m ≤ 579) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 560 38001600 (by decide) (by decide +kernel)
  · exact witness 561 27518400 (by decide) (by decide +kernel)
  · exact witness 562 29937600 (by decide) (by decide +kernel)
  · exact witness 563 35703360 (by decide) (by decide +kernel)
  · exact witness 564 25280640 (by decide) (by decide +kernel)
  · exact witness 565 52972920 (by decide) (by decide +kernel)
  · exact witness 566 63835200 (by decide) (by decide +kernel)
  · exact witness 567 33633600 (by decide) (by decide +kernel)
  · exact witness 568 36590400 (by decide) (by decide +kernel)
  · exact witness 569 23284800 (by decide) (by decide +kernel)
  · exact witness 570 57456000 (by decide) (by decide +kernel)
  · exact witness 571 35985600 (by decide) (by decide +kernel)
  · exact witness 572 49533120 (by decide) (by decide +kernel)
  · exact witness 573 61047000 (by decide) (by decide +kernel)
  · exact witness 574 54331200 (by decide) (by decide +kernel)
  · exact witness 575 718848000 (by decide) (by decide +kernel)
  · exact witness 576 71285760 (by decide) (by decide +kernel)
  · exact witness 577 51408000 (by decide) (by decide +kernel)
  · exact witness 578 80308800 (by decide) (by decide +kernel)
  · exact witness 579 307077120 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part580 (m : ℕ) (ha : 580 ≤ m) (hb : m ≤ 599) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 580 107627520 (by decide) (by decide +kernel)
  · exact witness 581 71850240 (by decide) (by decide +kernel)
  · exact witness 582 849838080 (by decide) (by decide +kernel)
  · exact witness 583 38808000 (by decide) (by decide +kernel)
  · exact witness 584 46126080 (by decide) (by decide +kernel)
  · exact witness 585 344678400 (by decide) (by decide +kernel)
  · exact witness 586 51836400 (by decide) (by decide +kernel)
  · exact witness 587 946176000 (by decide) (by decide +kernel)
  · exact witness 588 95256000 (by decide) (by decide +kernel)
  · exact witness 589 32986800 (by decide) (by decide +kernel)
  · exact witness 590 80784000 (by decide) (by decide +kernel)
  · exact witness 591 74511360 (by decide) (by decide +kernel)
  · exact witness 592 94676400 (by decide) (by decide +kernel)
  · exact witness 593 82252800 (by decide) (by decide +kernel)
  · exact witness 594 62899200 (by decide) (by decide +kernel)
  · exact witness 595 39639600 (by decide) (by decide +kernel)
  · exact witness 596 254592000 (by decide) (by decide +kernel)
  · exact witness 597 88058880 (by decide) (by decide +kernel)
  · exact witness 598 53222400 (by decide) (by decide +kernel)
  · exact witness 599 434294784 (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem part600 (m : ℕ) (ha : 600 ≤ m) (hb : m ≤ 600) : ∃ n : ℕ, 1 ≤ n ∧ z n = m := by
  interval_cases m
  · exact witness 600 98841600 (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a111364_R1.H1 := by
  intro m hm
  by_cases h0 : m ≤ 19
  · exact part0 m (by omega) h0
  by_cases h20 : m ≤ 39
  · exact part20 m (by omega) h20
  by_cases h40 : m ≤ 59
  · exact part40 m (by omega) h40
  by_cases h60 : m ≤ 79
  · exact part60 m (by omega) h60
  by_cases h80 : m ≤ 99
  · exact part80 m (by omega) h80
  by_cases h100 : m ≤ 119
  · exact part100 m (by omega) h100
  by_cases h120 : m ≤ 139
  · exact part120 m (by omega) h120
  by_cases h140 : m ≤ 159
  · exact part140 m (by omega) h140
  by_cases h160 : m ≤ 179
  · exact part160 m (by omega) h160
  by_cases h180 : m ≤ 199
  · exact part180 m (by omega) h180
  by_cases h200 : m ≤ 219
  · exact part200 m (by omega) h200
  by_cases h220 : m ≤ 239
  · exact part220 m (by omega) h220
  by_cases h240 : m ≤ 259
  · exact part240 m (by omega) h240
  by_cases h260 : m ≤ 279
  · exact part260 m (by omega) h260
  by_cases h280 : m ≤ 299
  · exact part280 m (by omega) h280
  by_cases h300 : m ≤ 319
  · exact part300 m (by omega) h300
  by_cases h320 : m ≤ 339
  · exact part320 m (by omega) h320
  by_cases h340 : m ≤ 359
  · exact part340 m (by omega) h340
  by_cases h360 : m ≤ 379
  · exact part360 m (by omega) h360
  by_cases h380 : m ≤ 399
  · exact part380 m (by omega) h380
  by_cases h400 : m ≤ 419
  · exact part400 m (by omega) h400
  by_cases h420 : m ≤ 439
  · exact part420 m (by omega) h420
  by_cases h440 : m ≤ 459
  · exact part440 m (by omega) h440
  by_cases h460 : m ≤ 479
  · exact part460 m (by omega) h460
  by_cases h480 : m ≤ 499
  · exact part480 m (by omega) h480
  by_cases h500 : m ≤ 519
  · exact part500 m (by omega) h500
  by_cases h520 : m ≤ 539
  · exact part520 m (by omega) h520
  by_cases h540 : m ≤ 559
  · exact part540 m (by omega) h540
  by_cases h560 : m ≤ 579
  · exact part560 m (by omega) h560
  by_cases h580 : m ≤ 599
  · exact part580 m (by omega) h580
  exact part600 m (by omega) hm

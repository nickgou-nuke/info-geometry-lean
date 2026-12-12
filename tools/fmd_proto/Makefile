NVCC ?= nvcc
ARCH ?= sm_121
CXX_HOST ?= /usr/bin/g++
CC ?= cc

.PHONY: all clean test test-polar-bivector-sinkhorn

all: /tmp/libozaki2_preload.so /tmp/test_ozaki2_preload /tmp/bench_ozaki_head_to_head /tmp/mirror_descent_pade_ozaki2

/tmp/libozaki2_preload.so: ozaki2_preload.cu ozaki2_crt_engine.cuh
	$(NVCC) -O3 -arch=$(ARCH) -ccbin $(CXX_HOST) --shared -Xcompiler -fPIC ozaki2_preload.cu -o $@ -lcublas -ldl

/tmp/test_ozaki2_preload: test_ozaki2_preload.cu
	$(NVCC) -O3 -arch=$(ARCH) -ccbin $(CXX_HOST) test_ozaki2_preload.cu -o $@ -lcublas -lm

/tmp/bench_ozaki_head_to_head: bench_ozaki_head_to_head.cu
	$(NVCC) -O3 -arch=$(ARCH) -ccbin $(CXX_HOST) bench_ozaki_head_to_head.cu -o $@ -lcublas -ldl -lm

/tmp/mirror_descent_pade_ozaki2: mirror_descent_pade_ozaki2.cu ozaki2_crt_engine.cuh
	$(NVCC) -O3 -arch=$(ARCH) -ccbin $(CXX_HOST) mirror_descent_pade_ozaki2.cu -o $@ -lcublas -ldl -lm

/tmp/test_gradSlaterDet_sinkhorn: gradSlaterDet.c gradSlaterDet.h test_gradSlaterDet_sinkhorn.c
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -pedantic test_gradSlaterDet_sinkhorn.c gradSlaterDet.c -o $@ -lm

test-polar-bivector-sinkhorn: /tmp/test_gradSlaterDet_sinkhorn
	/tmp/test_gradSlaterDet_sinkhorn

test: all test-polar-bivector-sinkhorn
	LD_PRELOAD=/tmp/libozaki2_preload.so OZAKI2_MIN_DIM=1 OZAKI2_NUM_MODULI=16 /tmp/test_ozaki2_preload
	LD_PRELOAD=/tmp/libozaki2_preload.so OZAKI2_MIN_DIM=1 OZAKI2_NUM_MODULI=15 /tmp/test_ozaki2_preload
	/tmp/mirror_descent_pade_ozaki2

clean:
	rm -f /tmp/libozaki2_preload.so /tmp/test_ozaki2_preload /tmp/bench_ozaki_head_to_head /tmp/mirror_descent_pade_ozaki2
